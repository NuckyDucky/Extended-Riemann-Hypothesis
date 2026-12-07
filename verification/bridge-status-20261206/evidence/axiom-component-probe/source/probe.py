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
BASELINE_COMMIT = "570d4a570abc34ec38b1d79c7d9818ec9fc4f7e7"
INTERFACE_RUN = 47644316753
INTERFACE_ARTIFACT = 15985109165
INTERFACE_ARTIFACT_SHA256 = "0759318da0f5dfcf343d2bb07e1efb9a3002921b1da722d2d1381259fc72ae6f"
ROOT = "AxiomMainArchived.DedekindZetaZeroFree.dedekindZeta_ne_zero"
QUANTITATIVE = "AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero"
STATEMENT = "AxiomDedekindStableChallenge.statement"
ROOT_EXPR_HASHES = {
    "transportedTypeExpr": "abaec5bd20e3d9362fe6c6cd54b00d1a048f445c4001f2cc646405954f16547f",
    "expectedExpandedExpr": "e2c74210359b85d12ef866b6bf3fb5a17008d2ef078b0d3f47153f9d1e043752",
}
PROTECTED = {
    "verification/axiom-main-continuation/candidate_inputs.py":
        "f5e44535a34bf720124e28d6094c317fd74591359d3068794cc3f4c9a3d62296",
    "verification/axiom-main-continuation/continue_candidate.py":
        "8f128bbbc6fdd996da7697e8393e1dbb1eb0490e6b73f5d483b35498f5fc4fed",
    "verification/axiom-main-continuation/CandidateInterface.lean":
        "c2d4f15597dcd0b34fb9e583212729853582e090f2c0d8f111c7bf098e35d7d3",
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED_DEFINITIONS = {"DifferentiableOn", "DifferentiableWithinAt", "HasFDerivWithinAt"}
SECONDS_PER_PROCESS = 75
MAX_COMPARISONS = 16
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
    for relative, expected in PROTECTED.items():
        source = repo / relative
        require(source.is_file() and digest(source) == expected,
                "Protected original authentication/interface code changed: " + relative)
    directory = repo / "verification/axiom-main-continuation"
    loaded = []
    for name in ("candidate_inputs", "continue_candidate"):
        spec = importlib.util.spec_from_file_location(name, directory / (name + ".py"))
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
        loaded.append(module)
    authentication, orchestration = loaded
    for name, expected in authentication.PROTECTED.items():
        source = repo / "verification/axiom-main-native" / name
        require(source.is_file() and digest(source) == expected,
                "Protected native statement, replay, or provider gate changed: " + name)
    return authentication, orchestration


def validate_roots(value):
    require(value.get("accepted") is False and value.get("providerIssued") is False
            and value.get("transportedName") == ROOT
            and value.get("quantitativeName") == QUANTITATIVE
            and value.get("expectedStatementName") == STATEMENT
            and value.get("rootTypesIdentical") is True
            and value.get("privateImportsRequested") is True
            and value.get("importedModuleCount") == 5211,
            "The probe is not inspecting the exact complete imported root environment.")
    for key, expected in ROOT_EXPR_HASHES.items():
        expression = value.get(key)
        require(isinstance(expression, str) and sha256(expression.encode()).hexdigest() == expected,
                "The probe root expression differs from the authenticated completed mismatch: " + key)


def validate_plan(plan):
    require(plan.get("accepted") is False and plan.get("providerIssued") is False,
            "A component plan cannot claim acceptance.")
    axioms = plan.get("candidateAxiomReports", [])
    require(len(axioms) == 2 and {x.get("name") for x in axioms} == {ROOT, QUANTITATIVE}
            and all(len(x.get("axioms", [])) == 3 and set(x["axioms"]) == STANDARD for x in axioms),
            "The exact candidate roots did not pass their original three-axiom check.")
    inspection = plan.get("definitionInspection", {})
    names = inspection.get("definitionNames", [])
    require(inspection.get("maxDefinitionPairs") == 7 and inspection.get("maxDependencyDepth") == 2
            and inspection.get("completeTransitiveGraphClaimed") is False
            and len(names) == len(set(names)) and 3 <= len(names) <= 7
            and REQUIRED_DEFINITIONS <= set(names), "The bounded prerequisite scope changed.")
    comparisons = plan.get("comparisons", [])
    require(8 <= len(comparisons) <= MAX_COMPARISONS
            and [x.get("index") for x in comparisons] == list(range(len(comparisons))),
            "The comparison plan is oversized, incomplete, or has ambiguous indices.")
    seen = set()
    topology_slots = set()
    for item in comparisons:
        category, label = item.get("category"), item.get("label")
        require((category, label) not in seen, "Duplicate comparison in the discovered plan.")
        seen.add((category, label))
        require(isinstance(item.get("leftExpr"), str) and bool(item["leftExpr"])
                and isinstance(item.get("rightExpr"), str) and bool(item["rightExpr"])
                and isinstance(item.get("levelParameters"), list), "Missing exact compared expressions.")
        origin = item.get("origin", {})
        if category == "actual-root-topology":
            slot = origin.get("argumentIndex")
            require(origin.get("extractedDirectlyFromRootTypes") is True
                    and origin.get("candidateHead") == "AxiomMainArchived.DifferentiableOn"
                    and origin.get("nativeHead") == "DifferentiableOn"
                    and origin.get("argumentCount") == 12 and slot in (5, 9)
                    and label == f"DifferentiableOn.argument[{slot}]"
                    and item["levelParameters"] == [], "Topology input was reconstructed or changed.")
            topology_slots.add(slot)
        else:
            require(category in {"definition-type", "definition-value"} and label in names
                    and origin.get("candidateDeclaration") == "AxiomMainArchived." + label
                    and origin.get("nativeDeclaration") == label,
                    "A definition comparison does not name the inspected pair.")
    require(topology_slots == {5, 9}, "Both actual root topology arguments must be inspected.")
    require(all((category, name) in seen for name in REQUIRED_DEFINITIONS
                for category in ("definition-type", "definition-value")),
            "A required differentiability comparison is absent.")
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
                                 x["input"]["label"] != "HasFDerivWithinAt", x["input"]["index"]))
    return eligible[:MAX_WITNESSES]


def run(repo, work, output, expected_driver_sha256):
    output.mkdir(parents=True, exist_ok=False)
    auth, original = load_original(repo)
    require(repo == HERE.parents[1], "Probe source must belong to the current checkout.")
    require(original.capture(["git", "rev-parse", "HEAD"], repo) == os.environ.get("GITHUB_SHA"),
            "The probe checkout is not this workflow's commit.")
    source = HERE / "ComponentProbe.lean"
    require(digest(source) == expected_driver_sha256, "The probe differs from the cheap Lean smoke source.")
    auth.verify_bundle(repo, work)
    prefix = Path(original.capture(["lake", "env", "lean", "--print-prefix"], repo))
    lean = prefix / "bin/lean"
    require(original.capture([lean, "--version"], repo) == auth.VERSION, "Probe compiler differs.")
    require(original.capture(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"], repo)
            == auth.MATHLIB_COMMIT, "Probe Mathlib revision differs.")
    paths = [work / "quarantine", work / "objects"]
    paths.extend(sorted((repo / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env = dict(os.environ, LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, paths)))
    env.pop("LEAN_SRC_PATH", None)
    candidate = work / "quarantine" / f"{auth.CANDIDATE}.olean"
    challenge = work / "objects" / f"{auth.CHALLENGE}.olean"
    flags = [lean, "-j1", "-M14000", "--tstack=65536", "-DwarningAsError=true", "--run", source]
    summary = {
        "schemaVersion": 1, "accepted": False, "providerIssued": False,
        "fullNativeInterfaceProved": False, "independentReplayPerformed": False,
        "priorRootInterfaceStatus": "completed-mismatch",
        "priorRootObligationDischarged": False, "observationsOnly": True,
        "scope": "Exact component diagnostics only; all original provider gates remain unchanged",
        "currentRun": os.environ.get("GITHUB_RUN_ID"), "currentCommit": os.environ.get("GITHUB_SHA"),
        "candidateSourceRun": auth.RUN_ID, "candidateSourceCommit": auth.COMMIT,
        "candidateArtifactId": auth.ARTIFACT_ID, "candidateArtifactSha256": auth.ARTIFACT_SHA256,
        "candidateSha256": auth.CANDIDATE_SHA256, "sourceManifestSha256": auth.MANIFEST_SHA256,
        "priorInterfaceRun": INTERFACE_RUN, "priorInterfaceArtifact": INTERFACE_ARTIFACT,
        "priorInterfaceArtifactSha256": INTERFACE_ARTIFACT_SHA256,
        "rootExpressionSha256": ROOT_EXPR_HASHES, "lean": auth.VERSION, "mathlib": auth.MATHLIB_COMMIT,
        "protectedSourcesSha256": PROTECTED,
        "probeSourcesSha256": {p.name: digest(p) for p in HERE.glob("*")
                               if p.is_file() and p.suffix in {".py", ".lean"}},
        "secondsPerFreshProcess": SECONDS_PER_PROCESS, "maxComparisons": MAX_COMPARISONS,
        "maxEqualityWitnesses": MAX_WITNESSES, "diagnosticsCompleted": False,
        "comparisons": [], "equalityWitnesses": [],
    }
    write(output / "summary.json", summary)
    try:
        discovery = output / "discovery"
        discovery.mkdir()
        execution = original.command([*flags, "discover", "0", candidate, challenge, discovery],
                                     repo, env, output, "discover", SECONDS_PER_PROCESS)
        summary["discoveryExecution"] = execution
        require(execution["exitCode"] == 0 and not execution["timedOut"],
                "Component discovery did not complete; the raw compiler log is retained.")
        validate_roots(read(discovery / "root-types.json"))
        plan = read(discovery / "plan.json")
        comparisons = validate_plan(plan)
        summary["planSha256"] = digest(discovery / "plan.json")
        write(output / "summary.json", summary)

        def execute(mode, item):
            index = item["index"]
            label = f"{mode}-{index:02d}"
            directory = output / label
            directory.mkdir()
            execution = original.command([*flags, mode, str(index), candidate, challenge, directory],
                                         repo, env, output, label, SECONDS_PER_PROCESS)
            record = {"input": item, "execution": execution, "rawReport": {}}
            try:
                if execution["exitCode"] == 0 and not execution["timedOut"]:
                    report = read(directory / "result.json")
                    record["rawReport"] = report
                    validate_roots(read(directory / "root-types.json"))
                    require(read(directory / "input.json") == item,
                            "Fresh process expressions differ from the authenticated discovered pair.")
                    marker = f"AXIOM_COMPONENT_RESULT index={index} mode={mode} accepted=false"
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
        print("AXIOM_COMPONENT_PROTECTED_SOURCES_UNCHANGED")
    else:
        require(all((args.repo, args.work, args.out, args.expected_driver_sha256)), "Missing probe run arguments.")
        raise SystemExit(run(args.repo.resolve(), args.work.resolve(), args.out.resolve(), args.expected_driver_sha256))
