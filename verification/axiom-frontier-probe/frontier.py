"""Inspect the unexamined derivative frontier without rerunning known mismatches."""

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
FRONTIER = "HasFDerivAtFilter"
ARCHIVED = "AxiomMainArchived." + FRONTIER
CANDIDATE = "AxiomDedekindTransportedCandidate"
PRIOR_COMPONENT_COMMIT = "fc7ce377f654eac6d903624aac3d062375a41a4f"
PRIOR_COMPONENT_RUN = 47648330927
PRIOR_COMPONENT_JOB = 146078517273
PROTECTED = {
    "verification/axiom-component-probe/probe.py":
        "584df44ed03385868e85820049aa3c78c04e364e130f68eb4d8d27cc25bd495e",
    "verification/axiom-component-probe/ComponentProbe.lean":
        "c4cfb37f9bc7c2c2766721b8ea7cad86fdef3b2a18cf435e92ed13a76416f06a",
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
KINDS = {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
MAX_COMPARISONS = 3
SECONDS_PER_PROCESS = 75


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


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
        path = repo / relative
        require(path.is_file() and digest(path) == expected, "Protected previous component source changed: " + relative)
    spec = importlib.util.spec_from_file_location("axiom_component_probe_original",
        repo / "verification/axiom-component-probe/probe.py")
    previous = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = previous
    spec.loader.exec_module(previous)
    auth, runner = previous.load_original(repo)
    return previous, auth, runner


def validate_plan(plan, root_names):
    require(plan.get("accepted") is False and plan.get("providerIssued") is False,
            "A prerequisite inspection cannot claim acceptance.")
    axioms = plan.get("candidateAxiomReports", [])
    require(len(axioms) == 2 and {x.get("name") for x in axioms} == set(root_names)
            and all(len(x.get("axioms", [])) == 3 and set(x["axioms"]) == STANDARD for x in axioms),
            "The original root axiom boundary changed.")
    report = plan.get("frontierInspection", {})
    require(report.get("frontierName") == FRONTIER
            and report.get("maxRecordedDeclarations") == 32
            and report.get("completeTransitiveGraphClaimed") is False,
            "The bounded actual frontier scope changed.")
    names = report.get("actualDeclarationNames", [])
    declarations = report.get("declarations", [])
    require(len(names) == len(set(names)) and 2 <= len(names) <= 32
            and names == [x.get("name") for x in declarations],
            "The declaration inventory is incomplete or ambiguous.")
    by_name = {x["name"]: x for x in declarations}
    for item in declarations:
        require(type(item.get("present")) is bool, "Declaration presence was not observed.")
        if not item["present"]:
            require(set(item) == {"name", "present"}, "An absent declaration has guessed metadata.")
            continue
        require(item.get("kind") in KINDS and isinstance(item.get("owner"), str)
                and type(item.get("unsafe")) is bool and type(item.get("partial")) is bool
                and isinstance(item.get("levelParameters"), list)
                and isinstance(item.get("typeExpr"), str) and bool(item["typeExpr"])
                and (item.get("valueExpr") is None or isinstance(item["valueExpr"], str))
                and isinstance(item.get("typeConstants"), list)
                and isinstance(item.get("valueConstants"), list)
                and "kindDetails" in item, "Actual declaration kind, type, value, or dependencies are missing.")
        if item["kind"] == "inductive":
            constructors = item["kindDetails"].get("constructors", [])
            require(len(constructors) == len(set(constructors)) and bool(constructors),
                    "The actual inductive constructor inventory is missing or ambiguous.")
            for name in constructors:
                constructor = by_name.get(name, {})
                require(constructor.get("present") is True and constructor.get("kind") == "constructor"
                        and constructor.get("owner") == item["owner"]
                        and constructor.get("kindDetails", {}).get("inductive") == item["name"],
                        "An actual constructor was omitted or assigned to another inductive.")
            recursor = by_name.get(item["name"] + ".rec", {})
            rules = recursor.get("kindDetails", {}).get("rules", [])
            require(recursor.get("present") is True and recursor.get("kind") == "recursor"
                    and {x.get("constructor") for x in rules} == set(constructors)
                    and all(isinstance(x.get("rhsExpr"), str) and bool(x["rhsExpr"])
                            and isinstance(x.get("rhsConstants"), list) for x in rules),
                    "The actual recursor rules were omitted or truncated.")
    left, right = by_name.get(ARCHIVED, {}), by_name.get(FRONTIER, {})
    require(left.get("present") is True and right.get("present") is True
            and left.get("owner") == CANDIDATE and right.get("owner") != CANDIDATE
            and report.get("candidateKind") == left.get("kind")
            and report.get("nativeKind") == right.get("kind"),
            "The actual frontier declarations or their observed kinds differ from the report.")
    comparisons = plan.get("comparisons", [])
    require(len(comparisons) <= MAX_COMPARISONS
            and [x.get("index") for x in comparisons] == list(range(len(comparisons))),
            "The fresh frontier comparison plan is unbounded or ambiguous.")
    compatible_arities = len(left["levelParameters"]) == len(right["levelParameters"])
    safe_bodies = all(x["kind"] in {"definition", "opaque"} and not x["unsafe"] and not x["partial"]
                      and isinstance(x.get("valueExpr"), str) for x in (left, right))
    expected_categories = ["frontier-type", "frontier-constant"] if compatible_arities else []
    if compatible_arities and safe_bodies:
        expected_categories.append("frontier-value")
    require([x.get("category") for x in comparisons] == expected_categories,
            "Frontier comparisons were dropped or known old comparisons were repeated.")
    omitted = report.get("omittedComparisons", [])
    if not compatible_arities:
        require(any(x.get("reason") == "different universe-parameter arities" for x in omitted),
                "Omitted comparisons need the actual universe-arity observation.")
    elif not safe_bodies:
        require(any(x.get("category") == "frontier-value"
                    and x.get("candidateKind") == left["kind"] and x.get("nativeKind") == right["kind"]
                    and x.get("reason") == "body comparison requires two safe total definition/opaque values"
                    for x in omitted), "A skipped body comparison lacks the actual observed kinds.")
    for item in comparisons:
        origin = item.get("origin", {})
        require(item.get("label") == FRONTIER and item.get("levelParameters") == right["levelParameters"]
                and isinstance(item.get("leftExpr"), str) and bool(item["leftExpr"])
                and isinstance(item.get("rightExpr"), str) and bool(item["rightExpr"])
                and origin.get("candidateDeclaration") == ARCHIVED and origin.get("nativeDeclaration") == FRONTIER
                and origin.get("candidateKind") == left["kind"] and origin.get("nativeKind") == right["kind"]
                and origin.get("universeAlignment") == "same positional arguments, with native parameter names",
                "The compared frontier expressions are not bound to the observed declaration pair.")
    return comparisons


def run(repo, work, output, expected_driver_sha256):
    output.mkdir(parents=True, exist_ok=False)
    previous, auth, runner = load_original(repo)
    require(repo == HERE.parents[1], "Frontier source must belong to the current checkout.")
    require(runner.capture(["git", "rev-parse", "HEAD"], repo) == os.environ.get("GITHUB_SHA"),
            "The frontier checkout is not this workflow's commit.")
    source = HERE / "FrontierProbe.lean"
    require(digest(source) == expected_driver_sha256, "The driver differs from the hosted smoke source.")
    auth.verify_bundle(repo, work)
    prefix = Path(runner.capture(["lake", "env", "lean", "--print-prefix"], repo))
    lean = prefix / "bin/lean"
    require(runner.capture([lean, "--version"], repo) == auth.VERSION, "The frontier compiler differs.")
    require(runner.capture(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"], repo)
            == auth.MATHLIB_COMMIT, "The frontier Mathlib revision differs.")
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
        "priorRootObligationDischarged": False, "priorRootInterfaceStatus": "completed-mismatch",
        "observationsOnly": True, "frontier": FRONTIER,
        "priorComponentRun": PRIOR_COMPONENT_RUN, "priorComponentJob": PRIOR_COMPONENT_JOB,
        "priorComponentCommit": PRIOR_COMPONENT_COMMIT, "priorEightComparisonsRepeated": False,
        "currentRun": os.environ.get("GITHUB_RUN_ID"), "currentCommit": os.environ.get("GITHUB_SHA"),
        "candidateSourceRun": auth.RUN_ID, "candidateSourceCommit": auth.COMMIT,
        "candidateArtifactId": auth.ARTIFACT_ID, "candidateArtifactSha256": auth.ARTIFACT_SHA256,
        "candidateSha256": auth.CANDIDATE_SHA256, "sourceManifestSha256": auth.MANIFEST_SHA256,
        "rootExpressionSha256": previous.ROOT_EXPR_HASHES, "lean": auth.VERSION, "mathlib": auth.MATHLIB_COMMIT,
        "protectedPreviousComponentSourcesSha256": PROTECTED,
        "protectedAuthenticationSourcesSha256": previous.PROTECTED,
        "frontierSourcesSha256": {p.name: digest(p) for p in HERE.iterdir()
                                  if p.is_file() and p.suffix in {".py", ".lean"}},
        "secondsPerFreshProcess": SECONDS_PER_PROCESS, "maxComparisons": MAX_COMPARISONS,
        "inspectionCompleted": False, "diagnosticsCompleted": False, "comparisons": [],
    }
    write(output / "summary.json", summary)
    try:
        discovery = output / "discovery"
        discovery.mkdir()
        execution = runner.command([*flags, "discover", "0", candidate, challenge, discovery],
                                   repo, env, output, "discover", SECONDS_PER_PROCESS)
        summary["discoveryExecution"] = execution
        require(execution["exitCode"] == 0 and not execution["timedOut"],
                "Frontier inspection did not complete; raw compiler/resource evidence is retained.")
        previous.validate_roots(read(discovery / "root-types.json"))
        plan = read(discovery / "plan.json")
        comparisons = validate_plan(plan, (previous.ROOT, previous.QUANTITATIVE))
        marker = f"AXIOM_FRONTIER_PLAN comparisons={len(comparisons)} accepted=false"
        require((output / "discover.log").read_text().splitlines().count(marker) == 1,
                "Frontier discovery completion marker is absent or ambiguous.")
        summary.update(inspectionCompleted=True, planSha256=digest(discovery / "plan.json"),
                       candidateKind=plan["frontierInspection"]["candidateKind"],
                       nativeKind=plan["frontierInspection"]["nativeKind"])
        write(output / "summary.json", summary)
        for item in comparisons:
            index = item["index"]
            label = f"compare-{index:02d}"
            directory = output / label
            directory.mkdir()
            execution = runner.command([*flags, "compare", str(index), candidate, challenge, directory],
                                       repo, env, output, label, SECONDS_PER_PROCESS)
            record = {"input": item, "execution": execution, "rawReport": {}}
            try:
                if execution["exitCode"] == 0 and not execution["timedOut"]:
                    record["rawReport"] = read(directory / "result.json")
                    previous.validate_roots(read(directory / "root-types.json"))
                    require(read(directory / "input.json") == item,
                            "Fresh process expressions differ from the discovered frontier pair.")
                    marker = f"AXIOM_FRONTIER_RESULT index={index} mode=compare accepted=false"
                    require((output / (label + ".log")).read_text().splitlines().count(marker) == 1,
                            "Frontier completion marker is absent or ambiguous.")
                record["outcome"] = previous.classify("compare", index, execution, record["rawReport"])
            except (OSError, ValueError, KeyError) as error:
                record["outcome"] = {"status": "evidence-validation-error", "error": str(error),
                                     "comparisonCompleted": False, "matches": None}
            record["evidenceSha256"] = {p.name: digest(p) for p in directory.iterdir() if p.is_file()}
            summary["comparisons"].append(record)
            write(output / "summary.json", summary)
        summary["diagnosticsCompleted"] = all(x["outcome"].get("comparisonCompleted") is True
                                               for x in summary["comparisons"])
        summary["completedMatches"] = sum(x["outcome"].get("status") == "match" for x in summary["comparisons"])
        summary["completedMismatches"] = sum(x["outcome"].get("status") == "mismatch" for x in summary["comparisons"])
    except BaseException as error:
        summary["error"] = str(error)
        (output / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        raise
    finally:
        write(output / "summary.json", summary)
    print(json.dumps({k: summary[k] for k in ("inspectionCompleted", "diagnosticsCompleted", "candidateKind",
                                           "nativeKind", "completedMatches", "completedMismatches",
                                           "accepted", "providerIssued")}))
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
        print("AXIOM_FRONTIER_PROTECTED_SOURCES_UNCHANGED")
    else:
        require(all((args.repo, args.work, args.out, args.expected_driver_sha256)), "Missing frontier run arguments.")
        raise SystemExit(run(args.repo.resolve(), args.work.resolve(), args.out.resolve(), args.expected_driver_sha256))
