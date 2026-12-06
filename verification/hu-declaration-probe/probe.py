"""Diagnose exact imported component expressions; never issue a provider."""

from __future__ import annotations

import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import sys
import traceback

HERE = Path(__file__).resolve().parent
ROOT = "HuArchived.HeckeSevenEighths.heckeL_zeroFree"
STATEMENT = "HeckeSevenEighths.heckeL_zeroFreeStatement"
ROOT_EXPR_HASHES = {
    "transportedTypeExpr": "451437ee6e9f9ce771a599be90e099f4ab18aa0a8d998b2405e668c29050877b",
    "expectedExpandedExpr": "7e1a6205e18bd43a3abf934707169d4b8d7a0abc4af342d682207dc78cc0e226",
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REQUESTED = {"DifferentiableOn", "DifferentiableWithinAt", "HasFDerivWithinAt", "HasFDerivAtFilter"}
REQUIRED_DEFINITIONS = REQUESTED - {"HasFDerivAtFilter"}
KINDS = {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
SECONDS_PER_PROCESS = 120
DISCOVERY_SECONDS = 180
MAX_COMPARISONS = 10
MAX_WITNESSES = 3


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    h = sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def unique_object(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "Duplicate JSON key: " + key)
        value[key] = item
    return value


def read(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def load_original(repo):
    import candidate_inputs as authentication
    authentication.verify_sources(repo)
    return authentication


def capture(args, repo):
    import subprocess
    return subprocess.check_output([str(x) for x in args], cwd=repo, text=True).strip()


def command(args, repo, env, output, label, seconds):
    import signal
    import subprocess
    import time
    log = output / (label + ".log")
    resources = output / (label + ".resources.txt")
    started = time.monotonic()
    timed_out = False
    with log.open("x") as stream:
        with subprocess.Popen(["/usr/bin/time", "-v", "-o", str(resources), *map(str, args)],
                              cwd=repo, env=env, stdout=stream, stderr=subprocess.STDOUT,
                              start_new_session=True) as process:
            try:
                code = process.wait(timeout=seconds)
            except BaseException as error:
                try:
                    os.killpg(process.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    process.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    process.wait()
                if isinstance(error, subprocess.TimeoutExpired):
                    code, timed_out = 124, True
                else:
                    raise
    return {"args": list(map(str, args)), "exitCode": code, "timedOut": timed_out,
            "seconds": time.monotonic() - started, "logSha256": digest(log),
            "resourcesSha256": digest(resources) if resources.exists() else None}


def validate_roots(value):
    require(value.get("accepted") is False and value.get("providerIssued") is False
            and value.get("transportedName") == ROOT
            and value.get("expectedStatementName") == STATEMENT
            and value.get("privateImportsRequested") is True
            and type(value.get("importedModuleCount")) is int and value["importedModuleCount"] > 0,
            "The probe is not inspecting the authenticated imported roots.")
    for key, expected in ROOT_EXPR_HASHES.items():
        expression = value.get(key)
        require(isinstance(expression, str) and sha256(expression.encode()).hexdigest() == expected,
                "Root expression differs from the preserved completed mismatch: " + key)


def validate_plan(plan):
    require(plan.get("accepted") is False and plan.get("providerIssued") is False,
            "A declaration plan cannot claim acceptance.")
    axioms = plan.get("candidateAxiomReports", [])
    require(len(axioms) == 1 and axioms[0].get("name") == ROOT
            and len(axioms[0].get("axioms", [])) == 3 and set(axioms[0]["axioms"]) == STANDARD,
            "The candidate root did not pass its original three-axiom check.")
    inspection = plan.get("declarationInspection", {})
    names = inspection.get("requestedNames", [])
    require(set(names) == REQUESTED and len(names) == 4
            and inspection.get("completeTransitiveGraphClaimed") is False,
            "The exact bounded declaration scope changed.")
    declarations = inspection.get("declarations", [])
    by_name = {item.get("name"): item for item in declarations}
    require(len(by_name) == len(declarations), "Duplicate declaration records.")
    for name in REQUESTED:
        for actual in (name, "HuArchived." + name):
            item = by_name.get(actual, {})
            require(item.get("present") is True and item.get("kind") in KINDS
                    and isinstance(item.get("typeExpr"), str) and bool(item["typeExpr"])
                    and "valueExpr" in item and "kindData" in item
                    and isinstance(item.get("isUnsafe"), bool) and isinstance(item.get("isPartial"), bool),
                    "Requested declaration kind/type/value was not recorded: " + actual)
            if item["kind"] == "inductive":
                ctors = item.get("constructors")
                require(isinstance(ctors, list) and bool(ctors), "Missing inductive constructors.")
                require(all(by_name.get(ctor, {}).get("kind") == "constructor" for ctor in ctors),
                        "An actual constructor declaration was omitted.")
                rec = by_name.get(actual + ".rec", {})
                require(rec.get("kind") == "recursor" and isinstance(rec.get("recursorRules"), list),
                        "Actual recursor type/reduction rules were omitted.")
    comparisons = plan.get("comparisons", [])
    require(6 <= len(comparisons) <= MAX_COMPARISONS
            and [x.get("index") for x in comparisons] == list(range(len(comparisons))),
            "Comparison plan is oversized, incomplete, or ambiguous.")
    seen, topology_slots = set(), set()
    for item in comparisons:
        category, label = item.get("category"), item.get("label")
        require((category, label) not in seen, "Duplicate comparison.")
        seen.add((category, label))
        require(isinstance(item.get("leftExpr"), str) and bool(item["leftExpr"])
                and isinstance(item.get("rightExpr"), str) and bool(item["rightExpr"])
                and isinstance(item.get("levelParameters"), list), "Missing exact comparison expressions.")
        origin = item.get("origin", {})
        if category == "actual-root-topology":
            slot = origin.get("argumentIndex")
            require(origin.get("extractedDirectlyFromRootTypes") is True
                    and origin.get("candidateHead") == "HuArchived.DifferentiableOn"
                    and origin.get("nativeHead") == "DifferentiableOn"
                    and origin.get("argumentCount") == 12 and slot in (5, 9)
                    and label == f"DifferentiableOn.argument[{slot}]" and item["levelParameters"] == [],
                    "Actual root topology input was reconstructed or changed.")
            topology_slots.add(slot)
        else:
            require(category in {"declaration-type", "definition-value"} and label in REQUESTED
                    and origin.get("candidateDeclaration") == "HuArchived." + label
                    and origin.get("nativeDeclaration") == label
                    and origin.get("candidateKind") == by_name["HuArchived." + label]["kind"]
                    and origin.get("nativeKind") == by_name[label]["kind"],
                    "Comparison does not name its recorded declaration pair.")
    require(topology_slots == {5, 9}, "Both actual root topology arguments must be inspected.")
    require(all(("declaration-type", name) in seen for name in REQUESTED),
            "A required declaration-type comparison is absent.")
    for name in REQUESTED:
        pair = (by_name[name], by_name["HuArchived." + name])
        comparable = all(x["kind"] in {"definition", "opaque"}
                         and x["isUnsafe"] is False and x["isPartial"] is False for x in pair)
        require((("definition-value", name) in seen) == comparable,
                "Body-comparison eligibility disagrees with the actual kinds: " + name)
    return comparisons


def classify(mode, index, execution, report):
    """Unknown/error outcomes never become a Boolean mathematical verdict."""
    if execution.get("timedOut"):
        return {"status": "process-timeout", "comparisonCompleted": False, "matches": None}
    if execution.get("exitCode") != 0:
        return {"status": "process-error", "comparisonCompleted": False, "matches": None}
    require(report.get("accepted") is False and report.get("providerIssued") is False
            and report.get("fullNativeInterfaceProved") is False
            and report.get("independentReplayPerformed") is False
            and report.get("index") == index and report.get("mode") == mode,
            "A diagnostic result changed its index, mode, or claim scope.")
    result = report.get("result", {})
    if mode == "compare":
        status = result.get("status")
        if status in {"match", "mismatch"}:
            require(result.get("comparisonCompleted") is True
                    and result.get("matches") is (status == "match"),
                    "A completed comparison has an inconsistent Boolean verdict.")
        else:
            require(status == "kernel-comparison-error" and result.get("comparisonCompleted") is False
                    and result.get("matches") is None and isinstance(result.get("error"), str),
                    "A kernel error was confused with a completed mismatch.")
    elif result.get("status") == "kernel-checked-equality":
        require(result.get("kernelChecked") is True and result.get("standardAxiomsOnly") is True
                and set(result.get("axioms", [])) <= STANDARD
                and result.get("exportedProviderObject") is False
                and isinstance(result.get("typeExpr"), str) and isinstance(result.get("proofExpr"), str),
                "An equality witness was not kernel checked within the permitted axiom boundary.")
    else:
        require(result.get("status") == "kernel-witness-error" and result.get("kernelChecked") is False,
                "Unexpected equality-witness outcome.")
    return result


def select_witnesses(items):
    eligible = [x for x in items if x.get("outcome", {}).get("status") == "match"
                and x["outcome"].get("comparisonCompleted") is True
                and x["outcome"].get("matches") is True]
    eligible.sort(key=lambda x: (x["input"]["category"] != "actual-root-topology",
                                 x["input"]["label"] != "HasFDerivAtFilter", x["input"]["index"]))
    return eligible[:MAX_WITNESSES]


def run(repo, work, output, expected_driver_sha256):
    output.mkdir(parents=True, exist_ok=False)
    auth = load_original(repo)
    require(repo == HERE.parents[1], "Probe source must belong to the current checkout.")
    require(capture(["git", "rev-parse", "HEAD"], repo) == os.environ.get("GITHUB_SHA"),
            "The probe checkout is not this workflow's commit.")
    source = HERE / "DeclarationProbe.lean"
    require(digest(source) == expected_driver_sha256, "The probe differs from the cheap Lean smoke source.")
    auth.verify_bundle(repo, work)
    prefix = Path(capture(["lake", "env", "lean", "--print-prefix"], repo))
    lean = prefix / "bin/lean"
    require(capture([lean, "--version"], repo) == auth.VERSION, "Probe compiler differs.")
    require(capture(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"], repo)
            == auth.MATHLIB_COMMIT, "Probe Mathlib revision differs.")
    # Expose only the authenticated challenge family, not any other emitted object.
    import shutil
    native_imports = output / "native-imports"
    native_imports.mkdir()
    for file in (work / "objects").glob(auth.CHALLENGE + ".olean*"):
        shutil.copyfile(file, native_imports / file.name)
    paths = [work / "quarantine", native_imports]
    paths.extend(sorted((repo / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env = dict(os.environ, LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, paths)))
    env.pop("LEAN_SRC_PATH", None)
    candidate = work / "quarantine" / f"{auth.CANDIDATE}.olean"
    challenge = native_imports / f"{auth.CHALLENGE}.olean"
    flags = [lean, "-j1", "-M12000", "--tstack=65536", "-DwarningAsError=true", "--run", source]
    summary = {
        "schemaVersion": 1, "accepted": False, "providerIssued": False,
        "fullNativeInterfaceProved": False, "independentReplayPerformed": False,
        "priorRootInterfaceStatus": "completed-mismatch",
        "priorRootObligationDischarged": False, "observationsOnly": True,
        "scope": "Exact declaration and component diagnostics only; all original provider gates remain unchanged",
        "currentRun": os.environ.get("GITHUB_RUN_ID"), "currentCommit": os.environ.get("GITHUB_SHA"),
        "candidateSourceRun": auth.RUN_ID, "candidateSourceCommit": auth.COMMIT,
        "candidateArtifactId": auth.ARTIFACT_ID, "candidateArtifactSha256": auth.ARTIFACT_SHA256,
        "candidateSha256": auth.CANDIDATE_SHA256, "sourceManifestSha256": auth.MANIFEST_SHA256,
        "priorInterfaceRun": auth.RUN_ID, "priorInterfaceArtifact": 15996084683,
        "priorInterfaceArtifactSha256": "0463b2682e787e66d0b27cde3cb3e5ad1e7c9c760d7d0b156ff83cede903d7a0",
        "rootExpressionSha256": ROOT_EXPR_HASHES, "lean": auth.VERSION, "mathlib": auth.MATHLIB_COMMIT,
        "protectedSourcesSha256": auth.PROTECTED,
        "probeSourcesSha256": {p.name: digest(p) for p in HERE.glob("*")
                               if p.is_file() and p.suffix in {".py", ".lean"}},
        "secondsPerFreshProcess": SECONDS_PER_PROCESS, "maxComparisons": MAX_COMPARISONS,
        "maxEqualityWitnesses": MAX_WITNESSES, "discoverySeconds": DISCOVERY_SECONDS, "diagnosticsCompleted": False,
        "comparisons": [], "equalityWitnesses": [],
    }
    write(output / "summary.json", summary)
    try:
        discovery = output / "discovery"
        discovery.mkdir()
        execution = command([*flags, "discover", "0", candidate, challenge, discovery],
                                     repo, env, output, "discover", DISCOVERY_SECONDS)
        summary["discoveryExecution"] = execution
        require(execution["exitCode"] == 0 and not execution["timedOut"],
                "Component discovery did not complete; the raw compiler log is retained.")
        validate_roots(read(discovery / "root-types.json"))
        plan = read(discovery / "plan.json")
        comparisons = validate_plan(plan)
        require((output / "discover.log").read_text().splitlines().count(
            f"HU_DECLARATION_PLAN comparisons={len(comparisons)} accepted=false") == 1,
            "Discovery completion marker is absent or ambiguous.")
        summary["planSha256"] = digest(discovery / "plan.json")
        write(output / "summary.json", summary)

        def execute(mode, item):
            index = item["index"]
            label = f"{mode}-{index:02d}"
            directory = output / label
            directory.mkdir()
            execution = command([*flags, mode, str(index), candidate, challenge, directory],
                                         repo, env, output, label, SECONDS_PER_PROCESS)
            record = {"input": item, "execution": execution, "rawReport": {}}
            try:
                if execution["exitCode"] == 0 and not execution["timedOut"]:
                    report = read(directory / "result.json")
                    record["rawReport"] = report
                    validate_roots(read(directory / "root-types.json"))
                    require(read(directory / "input.json") == item,
                            "Fresh process expressions differ from the authenticated discovered pair.")
                    marker = f"HU_DECLARATION_RESULT index={index} mode={mode} accepted=false"
                    require((output / (label + ".log")).read_text().splitlines().count(marker) == 1,
                            "Diagnostic completion marker is absent or ambiguous.")
                record["outcome"] = classify(mode, index, execution, record["rawReport"])
            except (OSError, ValueError, KeyError) as error:
                record["outcome"] = {"status": "evidence-validation-error", "error": str(error),
                                     "comparisonCompleted": False, "matches": None}
            record["evidenceSha256"] = {p.name: digest(p) for p in directory.iterdir() if p.is_file()}
            return record

        for item in comparisons:
            summary["comparisons"].append(execute("compare", item))
            write(output / "summary.json", summary)
        for record in select_witnesses(summary["comparisons"]):
            summary["equalityWitnesses"].append(execute("witness", record["input"]))
            write(output / "summary.json", summary)
        summary["diagnosticsCompleted"] = (
            len(summary["comparisons"]) == len(comparisons)
            and all(x["outcome"].get("comparisonCompleted") is True for x in summary["comparisons"])
            and all(x["outcome"].get("kernelChecked") is True for x in summary["equalityWitnesses"]))
        summary["completedMatches"] = sum(x["outcome"].get("status") == "match" for x in summary["comparisons"])
        summary["completedMismatches"] = sum(x["outcome"].get("status") == "mismatch" for x in summary["comparisons"])
    except BaseException as error:
        summary["error"] = str(error)
        (output / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        raise
    finally:
        write(output / "summary.json", summary)
    print(json.dumps({k: summary[k] for k in (
        "diagnosticsCompleted", "completedMatches", "completedMismatches", "accepted", "providerIssued")}))
    return 0 if summary["diagnosticsCompleted"] else 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-sources", type=Path)
    parser.add_argument("--repo", type=Path)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--expected-driver-sha256")
    args = parser.parse_args()
    if args.verify_sources:
        load_original(args.verify_sources.resolve())
        print("HU_DECLARATION_PROTECTED_SOURCES_UNCHANGED")
    else:
        require(all((args.repo, args.work, args.out, args.expected_driver_sha256)), "Missing probe run arguments.")
        raise SystemExit(run(args.repo.resolve(), args.work.resolve(), args.out.resolve(), args.expected_driver_sha256))
