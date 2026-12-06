"""Seal and re-inspect an explicitly unaccepted AxiomMath transport candidate.

This file cannot issue the existing accepted transport/provider receipts. A
saved candidate only avoids repeating parsing, relocation, and initial replay
when diagnosing the exact-statement mismatch.
"""

import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_COMMIT = "56a005855ea17e0b0958f73ec801ae140b0a1679"
VERSION = f"Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit {LEAN_COMMIT}, Release)"
CANDIDATE = "AxiomDedekindTransportedCandidate"
CHALLENGE = "AxiomDedekindStableChallenge"
CONFIGS = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")


def digest(path):
    with path.open("rb") as source:
        return file_digest(source, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write(path, value):
    with path.open("x", encoding="utf-8") as target:
        json.dump(value, target, indent=2)
        target.write("\n")


def capture(args, repo):
    return subprocess.check_output([str(arg) for arg in args], cwd=repo, text=True).strip()


def candidate_files(work):
    for base, module in ((work / "quarantine", CANDIDATE), (work / "objects", CHALLENGE)):
        root = base / f"{module}.olean"
        if not root.is_file():
            raise ValueError(f"The diagnostic checkpoint is missing {root.name}.")
        for suffix in ("", ".private", ".server"):
            path = Path(str(root) + suffix)
            if path.is_file():
                yield path


def seal(repo, work):
    quarantine = work / "quarantine"
    checkpoint = read(quarantine / "candidate-checkpoint.json")
    if (checkpoint.get("accepted") is not False
            or checkpoint.get("kernelReplayCompleted") is not True
            or checkpoint.get("exactTargetChecked") is not False):
        raise ValueError("The candidate's saved status is not the required unaccepted pre-target checkpoint.")
    if not (quarantine / "original-statement.json").is_file():
        raise ValueError("The candidate is missing the original statement needed for diagnostic continuation.")
    if (work / "lean-version.txt").read_text().strip() != VERSION:
        raise ValueError("The candidate was produced by another compiler.")
    mathlib = capture(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"], repo)
    if mathlib != MATHLIB_COMMIT:
        raise ValueError("The candidate used another Mathlib snapshot.")
    source_hashes = {}
    for source in sorted(HERE.rglob("*")):
        if source.is_file() and (source.suffix in {".lean", ".py", ".sh", ".json", ".ndjson", ".md"}
                                 or source.name == "LICENSE"):
            relative = source.relative_to(HERE)
            target = quarantine / "source" / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
            source_hashes[str(relative)] = digest(target)
    configs = {}
    for name in CONFIGS:
        target = quarantine / "source-configs" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / name, target)
        configs[name] = digest(target)
    paths = list(candidate_files(work))
    paths.extend(path for path in quarantine.rglob("*") if path.is_file())
    paths.extend(path for path in (work / "logs").rglob("*") if path.is_file())
    for relative in ("lean-version.txt", "phase.txt", "input/authenticated.json"):
        if (work / relative).is_file():
            paths.append(work / relative)
    files = {str(path.relative_to(work)): digest(path) for path in sorted(set(paths))}
    required = "input/authenticated.json"
    if required not in files:
        raise ValueError("The candidate lacks authenticated original input provenance.")
    write(quarantine / "hygiene-manifest.json", {
        "schemaVersion": 1, "accepted": False, "quarantined": True,
        "scope": "diagnostic continuation only; exact target and public-provider gates remain unsatisfied",
        "candidateModule": CANDIDATE, "challengeModule": CHALLENGE,
        "auditBranchCommit": capture(["git", "rev-parse", "HEAD"], repo),
        "runId": os.environ.get("GITHUB_RUN_ID"), "runAttempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "lean": VERSION, "mathlib": mathlib,
        "sourceSha256": source_hashes, "configurationSha256": configs,
        "files": files,
        "statementDiagnosticsPresent": (quarantine / "statement-diagnostics.json").is_file(),
        "newDiagnosticDriverMayDiffer": True,
        "automaticPromotionToAcceptedProvider": False,
    })
    print("AXIOM_MAIN_QUARANTINED_CHECKPOINT_SEALED")


def verify(repo, work):
    manifest = read(work / "quarantine/hygiene-manifest.json")
    if (manifest.get("schemaVersion") != 1 or manifest.get("accepted") is not False
            or manifest.get("quarantined") is not True
            or manifest.get("candidateModule") != CANDIDATE
            or manifest.get("challengeModule") != CHALLENGE
            or manifest.get("lean") != VERSION or manifest.get("mathlib") != MATHLIB_COMMIT
            or manifest.get("automaticPromotionToAcceptedProvider") is not False):
        raise ValueError("The saved bundle is not an authenticated diagnostic-only checkpoint.")
    for relative, expected in manifest["files"].items():
        path = work / relative
        if path.is_symlink() or not path.resolve().is_relative_to(work.resolve()) or digest(path) != expected:
            raise ValueError(f"A saved checkpoint file changed: {relative}")
    for name in CONFIGS:
        if digest(repo / name) != manifest["configurationSha256"][name]:
            raise ValueError(f"The current stable configuration differs from the checkpoint: {name}")
    if digest(HERE / f"{CHALLENGE}.lean") != manifest["sourceSha256"][f"{CHALLENGE}.lean"]:
        raise ValueError("The exact stable challenge source changed.")
    if digest(HERE / "ReplayOne.lean") != manifest["sourceSha256"]["ReplayOne.lean"]:
        raise ValueError("The independent replay checker differs from the saved checkpoint.")
    expected_objects = {str(path.relative_to(work)) for path in candidate_files(work)}
    actual_objects = {str(path.relative_to(work)) for path in work.rglob("*.olean*")}
    if expected_objects != actual_objects or not expected_objects.issubset(manifest["files"]):
        raise ValueError("The diagnostic-only bundle contains missing or additional Lean objects.")
    subprocess.run([sys.executable, HERE / "axiom_main_gate.py", "sources"], cwd=repo, check=True)
    return manifest


def inspect(repo, work, output):
    if output is None:
        raise ValueError("inspect requires a fresh --out directory.")
    output.mkdir()
    manifest = verify(repo, work)
    # This rebuilds no archived theorem. It only obtains the unchanged native
    # imports needed to load and independently replay the saved candidate.
    with (output / "cache.log").open("w") as log:
        subprocess.run(["lake", "exe", "cache", "get", "Mathlib.NumberTheory.NumberField.DedekindZeta",
                        "Mathlib.Analysis.CStarAlgebra.Classes"], cwd=repo, stdout=log,
                       stderr=subprocess.STDOUT, check=True, timeout=900)
    prefix = Path(capture(["lake", "env", "lean", "--print-prefix"], repo))
    lean = prefix / "bin/lean"
    if capture([lean, "--version"], repo) != VERSION:
        raise ValueError("The diagnostic continuation uses another Lean compiler.")
    if capture(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"], repo) != MATHLIB_COMMIT:
        raise ValueError("The diagnostic continuation uses another Mathlib snapshot.")
    paths = [work / "quarantine", work / "objects"]
    paths.extend(sorted((repo / ".lake/packages").glob("*/.lake/build/lib/lean")))
    candidate = work / "quarantine" / f"{CANDIDATE}.olean"
    env = dict(os.environ, LEAN_SYSROOT=str(prefix), LEAN_PATH=os.pathsep.join(map(str, paths)),
               ERH_BATCH_MODULE=CANDIDATE, ERH_BATCH_OLEAN=str(candidate))
    write(output / "continuation-manifest.json", {
        "accepted": False, "scope": "diagnostic-only continuation; cannot issue a provider receipt",
        "originalAuditCommit": manifest["auditBranchCommit"],
        "checkpointManifestSha256": digest(work / "quarantine/hygiene-manifest.json"),
        "currentDriverSha256": digest(HERE / "AxiomMainNativeReplay.lean"),
        "originalDriverSha256": manifest["sourceSha256"]["AxiomMainNativeReplay.lean"],
        "lean": VERSION, "mathlib": MATHLIB_COMMIT,
    })
    with (output / "candidate-replay.log").open("w") as log:
        subprocess.run([lean, "-j1", "-M10500", "--tstack=65536", HERE / "ReplayOne.lean"],
                       cwd=repo, env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=1800)
    if f"KERNEL_REPLAY {CANDIDATE}" not in (output / "candidate-replay.log").read_text().splitlines():
        raise ValueError("The retained candidate did not receive its exact-object independent replay marker.")
    report = output / "statement-inspection"
    with (output / "inspection.log").open("w") as log:
        result = subprocess.run([lean, "-j1", "-M10500", "--tstack=65536", "--run",
                                 HERE / "AxiomMainNativeReplay.lean", "inspect-candidate", candidate, report],
                                cwd=repo, env=env, stdout=log, stderr=subprocess.STDOUT, timeout=1800)
    write(output / "diagnostic-result.json", {
        "accepted": False, "independentCandidateReplayPassed": True,
        "inspectionExitCode": result.returncode, "providerIssued": False,
        "inspectionLogSha256": digest(output / "inspection.log"),
    })
    if result.returncode:
        raise SystemExit(result.returncode)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("seal", "verify", "inspect"))
    parser.add_argument("repo", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    repo, work = args.repo.resolve(), args.work.resolve()
    if args.phase == "seal":
        seal(repo, work)
    elif args.phase == "verify":
        verify(repo, work)
        print("AXIOM_MAIN_QUARANTINED_CHECKPOINT_HASHES_VERIFIED")
    else:
        inspect(repo, work, args.out.resolve() if args.out else None)


if __name__ == "__main__":
    main()
