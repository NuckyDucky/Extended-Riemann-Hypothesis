"""Execute the complete Python registry in the source context of each test.

Use the existing unittest execution and verdict rules unchanged. Snapshot tests
are executed in their exact pinned Git source tree, not in an isolated blob
directory. The two original Hu configuration controls receive the original
configuration as an explicit fixture, never as a change to the active project.
"""
from collections import defaultdict
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import traceback

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
CONFIG_PIN = "388230f992d2b49255e26b648716bc497be9a781"
CONFIG_HASHES = {
    "lean-toolchain":"ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lakefile.toml":"d42a54f2b6c4682f1c81ef4f5056447c3fb1553cd70902c022ed4ad58fa98e7f",
    "lake-manifest.json":"3cb1f8cd0b6af6bf1a5f7c9d11f5dd726eaf6cf2c23c5218db431f9f29037ac5",
}
HU_FIXTURES = {
    "verification/hu-compatible-provider/tests/test_provider.py",
    "verification/hu-memory-repair/tests/test_memory_control.py",
}

def git(*args):
    return subprocess.check_output(["git","-C",str(REPO),*args])

def need(ok, reason):
    if not ok:
        raise ValueError(reason)

def save(path, data):
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")

def sha(data):
    return hashlib.sha256(data).hexdigest()

def run(out):
    out.mkdir(parents=True,exist_ok=False)
    spec=importlib.util.spec_from_file_location(
        "original_registry_runner",REPO/"verification/python-verification-suite/run_suite.py")
    runner=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    head=git("rev-parse","HEAD").decode().strip()
    receipt={"schema":"erh-integrated-context-regression-v1","sourceCommit":head,
             "originalRunnerUnchanged":True,"proofAcceptanceIssued":False,
             "fullERHAccepted":False,"contextualRegressionPassed":False,"testResults":[]}
    try:
        paths=runner.tracked_verifiers(REPO)
        registry=json.loads((REPO/"verification/python-verification-suite/registry.json").read_text())
        receipt["registry"]=runner.validate_registry(REPO,paths,registry)
        records=[runner.classify_and_compile(REPO,p) for p in paths]
        receipt["registeredPaths"]=records
        need(all(r["syntaxChecked"] for r in records),"A registered Python source failed syntax checks")
        snapshots=json.loads((HERE/"revision-snapshots.json").read_text())
        historical={v["storagePath"]:(r,v) for r in snapshots["rows"]
                    for v in r["versions"] if not v["activeOriginal"]}
        activation=json.loads((HERE/"source-context-activation.json").read_text())
        for r in activation["entries"]:
            if r["backupPath"]:
                historical[r["backupPath"]]=(
                    {"path":r["path"]},
                    {"sha":r["previous"]["sha"],"sources":[{"commit":activation["priorIntegrationCommit"]}]})
        suites=[r["path"] for r in records if r["role"]=="unit-test"]
        contexts=defaultdict(list)
        for path in suites:
            if path in historical:
                row,version=historical[path]
                expected=version["sha"]
                need(git("rev-parse",head+":"+path).decode().strip()==expected,
                     "Snapshot test bytes changed")
                for origin in version["sources"]:
                    commit=origin["commit"]
                    actual=git("rev-parse",commit+":"+row["path"]).decode().strip()
                    need(actual==expected,"Historical test provenance changed")
                    contexts[(commit,False)].append((path,row["path"],expected))
            else:
                blob=git("rev-parse",head+":"+path).decode().strip()
                contexts[(head,path in HU_FIXTURES)].append((path,path,blob))
        receipt["plannedSuiteFiles"]=len(suites)
        receipt["plannedExecutions"]=sum(map(len,contexts.values()))
        save(out/"receipt.json",receipt)
        for index,((commit,fixture),entries) in enumerate(sorted(contexts.items())):
            label=f"context-{index:03d}"
            logdir=out/label
            logdir.mkdir()
            direct=commit==head and not fixture
            root=REPO if direct else out/(label+"-checkout")
            if not direct:
                subprocess.run(["git","-C",str(REPO),"worktree","add","--quiet","--detach",str(root),commit],check=True)
            try:
                context={"commit":commit,"historicalConfigFixture":fixture}
                if fixture:
                    context["configurationCommit"]=CONFIG_PIN
                    context["configurationHashes"]=CONFIG_HASHES
                    for name,expected in CONFIG_HASHES.items():
                        data=git("show",CONFIG_PIN+":"+name)
                        need(sha(data)==expected,"Original fixture configuration hash changed")
                        (root/name).write_bytes(data)
                for inventory_path,test_path,expected_blob in entries:
                    actual=subprocess.check_output(["git","-C",str(root),"hash-object",str(root/test_path)],text=True).strip()
                    need(actual==expected_blob,"Test source changed during context materialization")
                    result=runner.execute_unittest(root,test_path,logdir)
                    result.update(inventoryPath=inventory_path,context=context,gitBlob=expected_blob,
                                  log=label+"/"+result["log"])
                    receipt["testResults"].append(result)
                    print("PASS" if result["passed"] else "FAIL",inventory_path,commit[:8],flush=True)
                    save(out/"receipt.json",receipt)
            finally:
                if not direct:
                    subprocess.run(["git","-C",str(REPO),"worktree","remove","--force",str(root)],check=True)
        receipt["sourceCheckoutUnchanged"],receipt["checkoutChanges"]=runner.git_clean(REPO)
        receipt["failedExecutions"]=sum(not x["passed"] for x in receipt["testResults"])
        receipt["contextualRegressionPassed"]=(receipt["failedExecutions"]==0 and
                receipt["sourceCheckoutUnchanged"] and
                len(receipt["testResults"])==receipt["plannedExecutions"])
    except BaseException:
        (out/"failure.txt").write_text(traceback.format_exc())
        raise
    finally:
        save(out/"receipt.json",receipt)
    if not receipt["contextualRegressionPassed"]:
        raise SystemExit(1)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--out",type=Path,required=True)
    run(p.parse_args().out.resolve())
