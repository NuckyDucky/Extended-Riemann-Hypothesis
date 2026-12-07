"""Run separate candidate replay/interface probes; never issue a native provider."""

import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import time

from candidate_inputs import (ARTIFACT_ID, ARTIFACT_SHA256, CANDIDATE, CANDIDATE_SHA256,
                              CHALLENGE, COMMIT, MANIFEST_SHA256, MATHLIB_COMMIT,
                              RUN_ID, VERSION, digest, read, require, verify_bundle, write)

HERE = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {
    "main": "AxiomMainArchived.DedekindZetaZeroFree.dedekindZeta_ne_zero",
    "quantitative": "AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero",
}
STATEMENT = "AxiomDedekindStableChallenge.statement"


def capture(args, repo):
    return subprocess.check_output([str(x) for x in args], cwd=repo, text=True).strip()


def command(args, repo, env, output, label, seconds):
    log_path = output / f"{label}.log"
    resources = output / f"{label}.resources.txt"
    started = time.monotonic()
    timed_out = False
    with log_path.open("w", encoding="utf-8") as log:
        process = subprocess.Popen(["/usr/bin/time", "-v", "-o", str(resources),
                                    *map(str, args)], cwd=repo, env=env, stdout=log,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=seconds)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            code = 124
    return {"exitCode": code, "timedOut": timed_out,
            "elapsedSeconds": round(time.monotonic() - started, 3),
            "logSha256": digest(log_path),
            "resourcesSha256": digest(resources) if resources.is_file() else None}


def interface_passes(target, comparison, axioms, marker_count, execution):
    return (execution.get("exitCode") == 0 and execution.get("timedOut") is False
            and comparison.get("accepted") is False and comparison.get("providerIssued") is False
            and comparison.get("independentReplayCheckedByThisProcess") is False
            and comparison.get("target") == target
            and comparison.get("expectedStatement") == STATEMENT
            and comparison.get("standardAxiomsOnly") is True
            and comparison.get("kernelExactComparison") == {"status": "match", "comparisonCompleted": True, "matches": True}
            and axioms.get("accepted") is False and axioms.get("providerIssued") is False
            and axioms.get("target") == target and axioms.get("standardAxiomsOnly") is True
            and len(axioms.get("axioms", [])) == 3 and set(axioms.get("axioms", [])) == STANDARD
            and marker_count == 1)


def run(mode, repo, work, output):
    output.mkdir(parents=True, exist_ok=False)
    verify_bundle(repo, work)
    prefix = Path(capture(["lake", "env", "lean", "--print-prefix"], repo))
    lean = prefix / "bin/lean"
    require(capture([lean, "--version"], repo) == VERSION, "Continuation compiler differs.")
    require(capture(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"], repo)
            == MATHLIB_COMMIT, "Continuation Mathlib revision differs.")
    paths = [work / "quarantine", work / "objects"]
    paths.extend(sorted((repo / ".lake/packages").glob("*/.lake/build/lib/lean")))
    candidate = work / "quarantine" / f"{CANDIDATE}.olean"
    challenge = work / "objects" / f"{CHALLENGE}.olean"
    env = dict(os.environ, LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, paths)),
               ERH_BATCH_MODULE=CANDIDATE, ERH_BATCH_OLEAN=str(candidate))
    env.pop("LEAN_SRC_PATH", None)
    result = {
        "schemaVersion": 1, "accepted": False, "providerIssued": False,
        "scope": "Candidate continuation only; original native provider and upstream-entry gates remain required",
        "mode": mode, "currentRun": os.environ.get("GITHUB_RUN_ID"),
        "currentCommit": os.environ.get("GITHUB_SHA"), "sourceRun": RUN_ID,
        "sourceCommit": COMMIT, "artifactId": ARTIFACT_ID, "artifactSha256": ARTIFACT_SHA256,
        "candidateSha256": CANDIDATE_SHA256, "sourceManifestSha256": MANIFEST_SHA256,
        "lean": VERSION, "mathlib": MATHLIB_COMMIT, "phasePassed": False,
        "originalSourceIdentityEvidenceReused": True,
        "independentReplayCheckedByThisJob": mode == "replay",
        "exactInterfaceCheckedByThisJob": mode == "interface",
        "driverSha256": {p.name: digest(p) for p in HERE.glob("*")
                         if p.is_file() and p.suffix in {".py", ".lean"}},
    }
    write(output / "result.json", result)
    flags = [lean, "-j1", "-M14000", "--tstack=65536"]
    if mode == "replay":
        execution = command([*flags, repo / "verification/axiom-main-native/ReplayOne.lean"],
                            repo, env, output, "independent-candidate-replay", 120 * 60)
        lines = (output / "independent-candidate-replay.log").read_text().splitlines()
        marker = f"KERNEL_REPLAY {CANDIDATE}"
        passed = execution["exitCode"] == 0 and not execution["timedOut"] and lines.count(marker) == 1
        result.update(phasePassed=passed, independentCandidateReplayPassed=passed,
                      replayExecution=execution, exactReplayMarkerCount=lines.count(marker))
    else:
        targets = {}
        for label, target in TARGETS.items():
            directory = output / label
            directory.mkdir()
            execution = command([*flags, "-DwarningAsError=true", "--run", HERE / "CandidateInterface.lean",
                                 "inspect", label, candidate, challenge, directory],
                                repo, env, output, f"interface-{label}", 30 * 60)
            comparison_path = directory / "comparison.json"
            axiom_path = directory / "axioms.json"
            comparison = read(comparison_path) if comparison_path.is_file() else {}
            axioms = read(axiom_path) if axiom_path.is_file() else {}
            lines = (output / f"interface-{label}.log").read_text().splitlines()
            marker_count = lines.count(f"AXIOM_CONTINUATION_EXACT_TYPE {target} {STATEMENT}")
            passed = interface_passes(target, comparison, axioms, marker_count, execution)
            targets[label] = {"target": target, "passed": passed, "execution": execution,
                              "comparison": comparison, "axioms": axioms, "exactTypeMarkerCount": marker_count}
            result["targets"] = targets
            write(output / "result.json", result)
        result["phasePassed"] = all(targets[label]["passed"] for label in TARGETS)
    write(output / "result.json", result)
    print(json.dumps({"mode": mode, "phasePassed": result["phasePassed"],
                      "accepted": False, "providerIssued": False}))
    return 0 if result["phasePassed"] else 1


def combine(results, current_run, current_commit):
    require(len(results) == 2 and {x.get("mode") for x in results} == {"interface", "replay"},
            "Expected one replay result and one interface result.")
    for result in results:
        require(result.get("schemaVersion") == 1 and result.get("accepted") is False
                and result.get("providerIssued") is False
                and result.get("currentRun") == current_run
                and result.get("currentCommit") == current_commit
                and result.get("sourceRun") == RUN_ID and result.get("sourceCommit") == COMMIT
                and result.get("artifactId") == ARTIFACT_ID
                and result.get("artifactSha256") == ARTIFACT_SHA256
                and result.get("candidateSha256") == CANDIDATE_SHA256
                and result.get("sourceManifestSha256") == MANIFEST_SHA256
                and result.get("lean") == VERSION and result.get("mathlib") == MATHLIB_COMMIT,
                "Continuation evidence does not identify the exact same source candidate and run.")
    replay = next(x for x in results if x["mode"] == "replay")
    interface = next(x for x in results if x["mode"] == "interface")
    require(replay.get("independentReplayCheckedByThisJob") is True
            and replay.get("exactInterfaceCheckedByThisJob") is False
            and interface.get("independentReplayCheckedByThisJob") is False
            and interface.get("exactInterfaceCheckedByThisJob") is True,
            "The replay and interface result scopes differ from their configured jobs.")
    replay_passed = (replay.get("phasePassed") is True
                     and replay.get("independentCandidateReplayPassed") is True
                     and replay.get("replayExecution", {}).get("exitCode") == 0
                     and replay.get("replayExecution", {}).get("timedOut") is False
                     and replay.get("exactReplayMarkerCount") == 1)
    target_results = interface.get("targets", {})
    interface_passed = interface.get("phasePassed") is True and set(target_results) == set(TARGETS)
    for label, target in TARGETS.items():
        record = target_results.get(label, {})
        comparison = record.get("comparison", {})
        axioms = record.get("axioms", {})
        interface_passed = interface_passed and record.get("passed") is True and record.get("target") == target \
            and interface_passes(target, comparison, axioms,
                                 record.get("exactTypeMarkerCount"), record.get("execution", {}))
    return {
        "schemaVersion": 1, "accepted": False, "providerIssued": False,
        "scope": "Independent candidate replay plus exact native interface and axiom checks; not native-provider issuance",
        "currentRun": current_run, "currentCommit": current_commit,
        "sourceRun": RUN_ID, "sourceCommit": COMMIT, "artifactId": ARTIFACT_ID,
        "artifactSha256": ARTIFACT_SHA256, "candidateSha256": CANDIDATE_SHA256,
        "independentCandidateReplayPassed": replay_passed,
        "exactInterfacesAndAxiomsPassed": bool(interface_passed),
        "continuationGatesPassed": replay_passed and bool(interface_passed),
        "remainingProviderGates": ["Native provider object issuance and exact-object replay",
                                   "Unchanged quantitative entry and upstream Main compilation/replay",
                                   "Original axiom_main_gate.py provider issuance"],
    }


def summarize(directory, output):
    paths = sorted(directory.glob("*/result.json"))
    output.mkdir(parents=True, exist_ok=False)
    try:
        results = []
        for path in paths:
            result = read(path)
            if result.get("mode") == "replay" and "replayExecution" in result:
                execution = result["replayExecution"]
                log = path.parent / "independent-candidate-replay.log"
                require(digest(log) == execution["logSha256"], "Replay log hash changed.")
                require(log.read_text().splitlines().count(f"KERNEL_REPLAY {CANDIDATE}")
                        == result["exactReplayMarkerCount"], "Replay marker count changed.")
            elif result.get("mode") == "interface":
                for label, record in result.get("targets", {}).items():
                    require(label in TARGETS, "Unexpected interface target label.")
                    log = path.parent / f"interface-{label}.log"
                    require(digest(log) == record["execution"]["logSha256"], "Interface log hash changed.")
                    marker = f"AXIOM_CONTINUATION_EXACT_TYPE {TARGETS[label]} {STATEMENT}"
                    require(log.read_text().splitlines().count(marker) == record["exactTypeMarkerCount"],
                            "Interface marker count changed.")
                    for filename, key in (("comparison.json", "comparison"), ("axioms.json", "axioms")):
                        evidence = path.parent / label / filename
                        actual = read(evidence) if evidence.is_file() else {}
                        require(actual == record[key], "Interface raw evidence differs from its summary.")
            results.append(result)
        report = combine(results, os.environ.get("GITHUB_RUN_ID"),
                         os.environ.get("GITHUB_SHA"))
        report["resultSha256"] = {str(path.relative_to(directory)): digest(path) for path in paths}
    except (ValueError, OSError) as error:
        report = {"accepted": False, "providerIssued": False, "continuationGatesPassed": False,
                  "error": str(error), "availableResults": [str(p.relative_to(directory)) for p in paths]}
    write(output / "continuation-summary.json", report)
    print(json.dumps(report, indent=2))
    return 0 if report["continuationGatesPassed"] else 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    one = sub.add_parser("run")
    one.add_argument("mode", choices=("replay", "interface"))
    one.add_argument("repo", type=Path)
    one.add_argument("work", type=Path)
    one.add_argument("output", type=Path)
    summary = sub.add_parser("summarize")
    summary.add_argument("directory", type=Path)
    summary.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.command == "run":
        raise SystemExit(run(args.mode, args.repo.resolve(), args.work.resolve(), args.output.resolve()))
    raise SystemExit(summarize(args.directory.resolve(), args.output.resolve()))
