"""Compile the complete combined source graph, without mathematical filtering.

The tracked Lake configuration and Lean sources are never edited. The generated
diagnostic configuration keeps all registered owners and adds every unambiguous
source-module owner discovered from the complete tracked Lean path inventory.
Different source owners of the same module are retained as conflicts, not
silently substituted. Compilation and resource errors are evidence, not proofs.
"""
from __future__ import annotations
import argparse
from collections import defaultdict
import copy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import subprocess
import time
import tomllib
import traceback

import overlap_diagnostics as controls

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
OVERLAY = REPO / "lakefile.integration-diagnostic.toml"
AGGREGATE_DIR = REPO / ".lake/integration-diagnostic-source"
AGGREGATE = "ERHIntegrationAll"
NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def save(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

def git(*args):
    return subprocess.check_output(["git", "-C", str(REPO), *args])

def module_path(module):
    return Path(*module.split(".")).with_suffix(".lean")

def names_for_library(library):
    names = list(dict.fromkeys(library.get("roots", [library["name"]]) + library.get("globs", [])))
    controls.require(all(NAME.fullmatch(n) for n in names),
                     "Unsupported registered module glob; preserve exact input and report it")
    return names

def registered_owners(config):
    owners = {}
    for library in config["lean_lib"]:
        root = Path(library.get("srcDir", "."))
        for name in names_for_library(library):
            controls.require(name not in owners, "Multiple configured owners: " + name)
            owners[name] = {"module": name, "path": (root / module_path(name)).as_posix(),
                            "sourceDir": root.as_posix(), "library": library["name"],
                            "ownerBasis": "original Lake configuration",
                            "compilerArguments": library.get("moreLeanArgs", [])}
    return owners

def tracked_sources():
    result = {}
    for item in git("ls-files", "--stage", "-z", "--", "*.lean").split(b"\0"):
        if not item:
            continue
        meta, path = item.split(b"\t", 1)
        mode, blob, stage = meta.decode("ascii").split()
        controls.require(stage == "0", "Unmerged source path in integration checkout")
        result[path.decode("utf-8")] = {"gitBlob": blob, "gitMode": mode}
    return result

def external_modules():
    # Actual package object directories and the pinned compact GRH source
    # directory, before project compilation. No name-based subject filtering.
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                     cwd=REPO, text=True).strip()
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=REPO, text=True).strip())
    roots = [Path(p) if Path(p).is_absolute() else REPO / p for p in search.split(os.pathsep) if p]
    roots.append(prefix / "lib/lean")
    external = set()
    for root in dict.fromkeys(roots):
        if not root.is_dir() or root == REPO / ".lake/build/lib/lean":
            continue
        for path in root.rglob("*.olean"):
            external.add(".".join(path.relative_to(root).with_suffix("").parts))
    grh_source = REPO / ".lake/packages/GRH/grh-compact/src"
    controls.require(grh_source.is_dir(), "Pinned compact GRH sources are absent")
    for path in grh_source.rglob("*.lean"):
        external.add(".".join(path.relative_to(grh_source).with_suffix("").parts))
    return external

def candidate(path, source_dirs, snapshots):
    if Path(path).name == "lakefile.lean":
        return None, None, "Lake configuration source, not an ordinary import"
    original = snapshots.get(path, path)
    relative = PurePosixPath(original)
    # Exact source paths in the target and adapter families have an explicit
    # module root. Other source paths use their longest configured source
    # directory; if no such directory exists, retain the parent-root probe.
    if original.startswith("verification/formal-target-integration/FormalTargets/") or original.startswith("verification/formal-target-integration/Exploratory/"):
        source = PurePosixPath("verification/formal-target-integration")
        basis = "exact formal integration source directory"
    else:
        choices = [d for d in source_dirs if d != PurePosixPath(".") and relative.is_relative_to(d)]
        if choices:
            source = max(choices, key=lambda d: len(d.parts))
            basis = "longest registered source directory"
        else:
            source = relative.parent
            basis = "provisional parent-directory source owner"
    rel = relative.relative_to(source)
    module = ".".join(rel.with_suffix("").parts)
    if not NAME.fullmatch(module):
        return module, None, "module path needs explicit Lean-name/owner resolution"
    physical = PurePosixPath(path)
    # The physical source directory for a preserved revision is derived
    # without changing its filename, contents, or original module name.
    for _ in rel.parts:
        physical = physical.parent
    return module, physical.as_posix(), basis

def prepare(out, budget):
    original = (REPO / "lakefile.toml").read_text()
    config = tomllib.loads(original)
    owners = registered_owners(config)
    original_owners = copy.deepcopy(owners)
    historical = json.loads((REPO / "verification/full-rebuild/registered-inventory.json").read_text())
    tracked = tracked_sources()
    manifest = json.loads((HERE / "revision-snapshots.json").read_text())
    snapshots = {v["storagePath"]:row["path"] for row in manifest["rows"]
                 for v in row["versions"] if not v["activeOriginal"] and row["path"].endswith(".lean")}
    source_dirs = {PurePosixPath(l.get("srcDir", ".")) for l in config["lean_lib"]}
    source_dirs.add(PurePosixPath("verification/formal-target-integration"))
    external = external_modules()
    by_path = {v["path"]:n for n,v in owners.items()}
    candidates = defaultdict(list)
    rows = []
    for path, identity in sorted(tracked.items()):
        row = {"path": path, **identity}
        if path in by_path:
            row.update(module=by_path[path], disposition="registered_owner",
                       sourceDir=owners[by_path[path]]["sourceDir"])
        else:
            name, root, basis = candidate(path, source_dirs, snapshots)
            row.update(module=name, sourceDir=root, ownerBasis=basis)
            if root is None:
                row["disposition"] = "source_owner_unresolved"
            else:
                candidates[name].append(row)
        rows.append(row)
    additional = defaultdict(list)
    for name, records in sorted(candidates.items()):
        if name in owners or name in external or len(records) != 1:
            for row in records:
                row.update(disposition="module_owner_conflict",
                           conflictingPaths=[v["path"] for v in records],
                           registeredOwner=owners.get(name, {}).get("path"),
                           externalModule=name in external)
            continue
        row = records[0]
        row["disposition"] = "unique_diagnostic_owner"
        root = row["sourceDir"]
        additional[root].append(name)
        owners[name] = {"module":name, "path":row["path"], "sourceDir":root,
                        "ownerBasis":row["ownerBasis"], "gitBlob":row["gitBlob"],
                        "compilerArguments":[]}
    # Ensure the complete formal target and adapter families are actually in
    # the joint graph. An unexpected owner collision is a recorded blocker,
    # not permission to replace or omit a formal target.
    expected_formal = {p.relative_to(REPO).as_posix()
        for d in ("FormalTargets", "Exploratory") for p in (HERE/d).glob("*.lean")}
    actual_formal = {v["path"] for v in owners.values()} & expected_formal
    controls.require(len(expected_formal & {p for p in tracked if "/FormalTargets/" in p}) == 41,
                     "Exact target module count changed")
    for name, owner in owners.items():
        path = REPO / owner["path"]
        owner["sourceExists"] = path.is_file()
        if path.is_file():
            owner["sourceSha256"] = digest(path)
            owner["gitBlob"] = tracked.get(owner["path"], {}).get("gitBlob")
    coverage = {"trackedLeanPaths":len(tracked), "registeredLibraries":len(config["lean_lib"]),
                "registeredRoots":len(original_owners), "historicalRegisteredRoots":historical["rootCount"],
                "historicalRootsMissingFromCurrentConfig":sorted(set(historical["owners"])-set(original_owners)),
                "additionalUniqueOwners":sum(len(v) for v in additional.values()),
                "jointRequestedModules":len(owners), "formalTargetAndAdapterPaths":len(expected_formal),
                "formalPathsInJointGraph":len(actual_formal),
                "formalPathsBlockedByOwnership":sorted(expected_formal-actual_formal),
                "missingConfiguredSourcePaths":[v for v in owners.values() if not v["sourceExists"]],
                "ownerConflictPaths":sum(r["disposition"]=="module_owner_conflict" for r in rows),
                "unresolvedOwnerPaths":sum(r["disposition"]=="source_owner_unresolved" for r in rows)}
    save(out/"complete-lean-path-inventory.json", {"coverage":coverage,"paths":rows,"jointOwners":owners,
          "scope":"Every tracked Lean file; no mathematical relevance ranking; conflicts remain open."})
    print("JOINT_SOURCE_COVERAGE", json.dumps(coverage), flush=True)

    # Only operational limits are adjusted in a disposable alternate Lake
    # file. Verify the parsed original libraries retain every other option.
    def resource_args(args):
        return [a for a in args if not re.fullmatch(r"-[jM]\d+", a)] + ["-j1", "-M"+str(budget)]
    changed = copy.deepcopy(config)
    blocks = re.split(r"(?m)(?=^\[\[)", original)
    lib_index = 0
    for i, block in enumerate(blocks):
        if not block.startswith("[[lean_lib]]"):
            continue
        old = config["lean_lib"][lib_index]
        args = resource_args(old.get("moreLeanArgs", []))
        replacement = "moreLeanArgs = " + json.dumps(args)
        pattern = r"(?m)^moreLeanArgs\s*=\s*\[[^\]]*\]"
        if "moreLeanArgs" in old:
            block, n = re.subn(pattern, lambda _: replacement, block)
            controls.require(n == 1, "Cannot change only resource arguments for "+old["name"])
        else:
            block = block.rstrip() + "\n" + replacement + "\n\n"
        blocks[i] = block
        changed["lean_lib"][lib_index]["moreLeanArgs"] = args
        lib_index += 1
    controls.require(lib_index == len(config["lean_lib"]), "Incomplete original configuration")
    generated = "".join(blocks)
    for i, (root, modules) in enumerate(sorted(additional.items())):
        library = {"name":f"IntegrationDiagnosticSources{i:04d}", "srcDir":root,
                   "roots":sorted(modules), "moreLeanArgs":resource_args([])}
        changed["lean_lib"].append(library)
        generated += "\n[[lean_lib]]\n"+"\n".join(k+" = "+json.dumps(v,ensure_ascii=False) for k,v in library.items())+"\n"
    AGGREGATE_DIR.mkdir(parents=True, exist_ok=False)
    joint = AGGREGATE_DIR/(AGGREGATE+".lean")
    controls.require(AGGREGATE not in owners and AGGREGATE not in external, "Aggregate module identity collision")
    joint.write_text("\n".join("import "+name for name in owners)+"\n")
    lib = {"name":"IntegrationDiagnosticAggregate", "srcDir":AGGREGATE_DIR.relative_to(REPO).as_posix(),
           "roots":[AGGREGATE], "moreLeanArgs":resource_args([])}
    changed["lean_lib"].append(lib)
    generated += "\n[[lean_lib]]\n"+"\n".join(k+" = "+json.dumps(v,ensure_ascii=False) for k,v in lib.items())+"\n"
    controls.require(tomllib.loads(generated)==changed, "Generated config changed non-resource original options")
    controls.require(not OVERLAY.exists(), "Diagnostic Lake configuration already exists")
    OVERLAY.write_text(generated)
    (out/"lakefile.integration-diagnostic.toml").write_text(generated)
    (out/(AGGREGATE+".lean")).write_bytes(joint.read_bytes())
    save(out/"joint-request.json", {"modules":list(owners),"aggregateModule":AGGREGATE,
         "coverage":coverage,"originalConfigSha256":digest(REPO/"lakefile.toml"),
         "generatedConfigSha256":digest(OVERLAY),"aggregateSourceSha256":digest(joint),
         "diagnosticOnly":True,"proofAcceptanceIssued":False})
    return owners, coverage

def stop_group(process):
    if process.poll() is not None:
        return
    try:
        os.killpg(process.pid, signal.SIGTERM)
        process.wait(timeout=20)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        process.wait()
    except ProcessLookupError:
        process.wait()

def monitored_build(args, env, log, out, seconds):
    initial = controls.resource_snapshot(out)
    started = time.monotonic()
    cursor = 0
    remainder = b""
    reason = None
    with log.open("wb") as stream:
        process = subprocess.Popen(args, cwd=REPO, env=env, stdout=stream,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            while process.poll() is None:
                try:
                    process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    pass
                with log.open("rb") as reader:
                    reader.seek(cursor)
                    chunk = reader.read()
                    cursor = reader.tell()
                data = remainder + chunk
                remainder = data[-512:]
                snap = controls.resource_snapshot(out)
                if re.search(rb"lean::memory_exception|excessive memory consumption detected|std::bad_alloc", data, re.I):
                    reason = "compiler_memory_exception"
                elif any(n > initial["oomKills"].get(k,n) for k,n in snap["oomKills"].items()):
                    reason = "runner_oom_kill"
                elif snap["effectiveAvailableMiB"] < 768:
                    reason = "runner_memory_headroom_exhausted"
                elif snap["freeDiskMiB"] < 2048:
                    reason = "runner_disk_headroom_exhausted"
                elif time.monotonic()-started > seconds:
                    reason = "bounded_runner_time_exhausted"
                print("JOINT_BUILD_PROGRESS", int(time.monotonic()-started), "seconds",
                      cursor, "log bytes", snap["effectiveAvailableMiB"], "MiB available", flush=True)
                if reason:
                    stop_group(process)
                    break
        finally:
            stop_group(process)
    return {"exitCode":process.returncode,"resourceStop":reason,
            "elapsedSeconds":round(time.monotonic()-started,3),"logSha256":digest(log),
            "resourcesBefore":initial,"resourcesAfter":controls.resource_snapshot(out)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--budget-seconds",type=int,default=18000)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    state={"schema":"erh-complete-combined-source-compilation-v1",
           "commit":git("rev-parse","HEAD").decode().strip(),"proofAcceptanceIssued":False,
           "fullJointCompilationPassed":False,"status":"preflight"}
    try:
        controls.verify()
        version=subprocess.check_output(["lean","--version"],cwd=REPO,text=True).strip()
        controls.require(controls.LEAN in version and "version 4.35.0," in version,"Compiler differs")
        manifest=json.loads((REPO/"lake-manifest.json").read_text())
        package_pins={}
        for package in manifest["packages"]:
            path=REPO/".lake/packages"/package["name"]
            if package.get("type")!="git":
                continue
            actual=subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()
            controls.require(actual==package["rev"],"Package revision differs: "+package["name"])
            package_pins[package["name"]]=actual
        resources=controls.resource_snapshot(out)
        budget=resources["leanBudgetMiB"]
        controls.require(budget>=controls.MIN_LEAN_MIB,"Insufficient measured memory for a full Mathlib import")
        state.update(lean=version,packagePins=package_pins,resourcePreflight=resources,
                     leanMemoryMiB=budget,diagnosticMathlibCache=True)
        save(out/"status.json",state)
        # Materialize every source scope named by the existing registered
        # builder. Retain each exact command outcome rather than dropping a
        # root if its source cannot be fetched.
        fetcher=REPO/"verification/stable-discriminant23-frontier/fetch_landau.py"
        state["materialization"]=[]
        for i, manifest_path in enumerate((None,
                "verification/stable-gaussian-pair-upstream/source-inputs.json",
                "verification/stable-gaussian-pair-landau/source-inputs.json")):
            cmd=["python3",str(fetcher)]
            if manifest_path:
                cmd += ["--manifest",str(REPO/manifest_path)]
            log=out/f"materialize-{i}.log"
            with log.open("wb") as stream:
                try:
                    rc=subprocess.run(cmd,cwd=REPO,stdout=stream,stderr=subprocess.STDOUT,timeout=1200).returncode
                except subprocess.TimeoutExpired:
                    rc=124
            state["materialization"].append({"manifest":manifest_path,"exitCode":rc,"logSha256":digest(log)})
        env=dict(os.environ,LEAN_NUM_THREADS="1",MATHLIB_NO_CACHE_ON_UPDATE="1")
        env.pop("LEAN_PATH",None)
        owners,coverage=prepare(out,budget)
        state["coverage"]=coverage
        state["status"]="compiling_complete_graph"
        save(out/"status.json",state)
        # All requested roots, and the one aggregate that imports them, are
        # submitted to a single Lake dependency graph. No --fail-fast: Lean/
        # Lake report actual failures while independent dependencies continue.
        command=["lake","-f",str(OVERLAY),"--no-cache","--no-ansi","build",
                 *["+"+name for name in owners],"+"+AGGREGATE]
        state["buildCommand"]=command
        save(out/"status.json",state)
        state["compilation"]=monitored_build(command,env,out/"joint-build.log",out,args.budget_seconds)
        aggregate_obj=REPO/".lake/build/lib/lean"/(AGGREGATE+".olean")
        state["aggregateObjectExists"]=aggregate_obj.is_file()
        state["fullJointCompilationPassed"]=(state["compilation"]["exitCode"]==0 and
                  state["compilation"]["resourceStop"] is None and aggregate_obj.is_file() and
                  not coverage["formalPathsBlockedByOwnership"])
        state["status"]="joint_compilation_completed" if state["fullJointCompilationPassed"] else "joint_compilation_incomplete"
        if not state["fullJointCompilationPassed"]:
            print((out/"joint-build.log").read_text(errors="replace")[-16000:],flush=True)
    except BaseException:
        state["status"]="joint_compilation_incomplete"
        (out/"failure.txt").write_text(traceback.format_exc())
        raise
    finally:
        # Complete object families and exact hashes remain available for
        # recovery; existence alone never means a source was accepted.
        build_roots=[REPO/".lake/build", REPO/".lake/packages/GRH/grh-compact/.lake/build"]
        files={}
        for root in build_roots:
            if root.is_dir():
                for path in sorted(root.rglob("*")):
                    if path.is_file() and not path.is_symlink():
                        files[path.relative_to(REPO).as_posix()]={"bytes":path.stat().st_size,"sha256":digest(path)}
        save(out/"build-object-inventory.json",files)
        state["retainedBuildFiles"]=len(files)
        state["originalLakefileUnchanged"]=git("diff","--name-only","HEAD","--","lakefile.toml","lake-manifest.json","lean-toolchain")==b""
        save(out/"status.json",state)
        print("JOINT_COMPILATION_STATUS",state["status"],"retained build files",len(files),flush=True)
    if not state["fullJointCompilationPassed"]:
        raise SystemExit(1)

if __name__=="__main__":
    main()
