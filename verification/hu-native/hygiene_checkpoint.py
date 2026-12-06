"""Preserve and diagnose a kernel-replayed Hu candidate without issuing a provider.

A saved candidate is not an accepted native theorem provider. All existing
native_gate.py issuance requirements remain separate and unchanged.
"""

import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess


HERE = Path(__file__).resolve().parent
CANDIDATE = "HuTransportedCandidate"
CHALLENGE = "HeckeStableChallenge"
STATEMENT = "HeckeSevenEighths.heckeL_zeroFreeStatement"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB_COMMIT = "56a005855ea17e0b0958f73ec801ae140b0a1679"
VERSION = f"Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit {LEAN_COMMIT}, Release)"
CHALLENGE_SHA = "0d42698e5a89be15ed15ca0eb76d4300f7d82a18ee85b5327bcfcb92125c5a55"
EXPORT_SHA = "0b5d603685aa6785090d5cd192cc658f36910579b30da7d9bf787737059603ee"
CONFIGS = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
SOURCES = ("HuNativeReplay.lean", "HeckeStableChallenge.lean", "HeckeSevenEighthsSolution.lean",
           "ReplayOne.lean", "native_gate.py", "run-native-provider.sh", "hygiene_checkpoint.py", "HYGIENE.md")


def require(condition, message):
    if not condition:
        raise ValueError(message)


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


def validate_checkpoint(checkpoint):
    require(checkpoint.get("schema") == "hu-quarantined-candidate-v1"
            and checkpoint.get("accepted") is False
            and checkpoint.get("candidateModule") == CANDIDATE
            and checkpoint.get("expectedStatementName") == STATEMENT
            and checkpoint.get("kernelReplayCompleted") is True
            and checkpoint.get("sourceIdentityChecksPassed") is True
            and checkpoint.get("postReplayHelperAndAnchorChecksPassed") is True
            and checkpoint.get("exactTargetChecked") is False
            and checkpoint.get("axiomCheckCompleted") is False
            and checkpoint.get("independentReplayCompleted") is False,
            "The saved candidate is not the required unaccepted post-kernel, pre-target checkpoint.")
    require(type(checkpoint.get("savedDeclarations")) is int
            and checkpoint["savedDeclarations"] > 0,
            "The candidate has no recorded replayed declarations.")


def object_files(work):
    for directory, module in ((work / "quarantine", CANDIDATE), (work / "objects", CHALLENGE)):
        root = directory / f"{module}.olean"
        require(root.is_file(), f"Missing retained object: {root}")
        for suffix in ("", ".private", ".server"):
            path = Path(str(root) + suffix)
            if path.is_file():
                yield path


def require_safe_file(work, relative):
    relative_path = Path(relative)
    require(not relative_path.is_absolute() and ".." not in relative_path.parts,
            f"Unsafe checkpoint path: {relative}")
    path = work / relative_path
    require(path.is_file() and not path.is_symlink()
            and path.resolve().is_relative_to(work.resolve()),
            f"Missing or unsafe checkpoint file: {relative}")
    return path


def seal(repo, work):
    quarantine = work / "quarantine"
    validate_checkpoint(read(quarantine / "candidate-checkpoint.json"))
    original = read(quarantine / "original-statement.json")
    require(original.get("accepted") is False and original.get("expectedStatementName") == STATEMENT,
            "The candidate is missing its original and native statement evidence.")
    require((work / "lean-version.txt").read_text().strip() == VERSION,
            "The candidate used another Lean compiler.")
    require(capture(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"], repo)
            == MATHLIB_COMMIT, "The candidate used another Mathlib snapshot.")
    require(digest(HERE / "HeckeStableChallenge.lean") == CHALLENGE_SHA,
            "The exact native challenge source changed.")
    provenance = read(work / "input/authenticated.json")
    require(provenance.get("originalExportSha256") == EXPORT_SHA
            and provenance.get("stableKernelReceipt", {}).get("accepted") is True,
            "The candidate lacks its authenticated original export provenance.")
    source_hashes = {}
    for name in SOURCES:
        target = quarantine / "source" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(HERE / name, target)
        source_hashes[name] = digest(target)
    configuration_hashes = {}
    for name in CONFIGS:
        target = quarantine / "source-configs" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / name, target)
        configuration_hashes[name] = digest(target)
    paths = list(object_files(work))
    paths.extend(path for path in quarantine.rglob("*") if path.is_file())
    paths.extend(path for path in (work / "logs").rglob("*") if path.is_file())
    for relative in ("lean-version.txt", "phase.txt", "input/authenticated.json", "interface.log", "transport.log"):
        paths.append(require_safe_file(work, relative))
    files = {str(path.relative_to(work)): digest(path) for path in sorted(set(paths))}
    write(quarantine / "hygiene-manifest.json", {
        "schema": "hu-quarantined-manifest-v1", "accepted": False, "quarantined": True,
        "scope": "diagnostic continuation only; never an accepted native Hu provider",
        "candidateModule": CANDIDATE, "challengeModule": CHALLENGE,
        "expectedStatementName": STATEMENT, "lean": VERSION, "mathlib": MATHLIB_COMMIT,
        "originalExportSha256": EXPORT_SHA,
        "auditBranchCommit": capture(["git", "rev-parse", "HEAD"], repo),
        "runId": os.environ.get("GITHUB_RUN_ID"), "runAttempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "sourceSha256": source_hashes, "configurationSha256": configuration_hashes,
        "files": files, "automaticPromotionToAcceptedProvider": False,
        "newDiagnosticDriverMayDiffer": True,
    })
    print("HU_NATIVE_QUARANTINED_CHECKPOINT_SEALED")


def verify(repo, work):
    manifest = read(work / "quarantine/hygiene-manifest.json")
    require(manifest.get("schema") == "hu-quarantined-manifest-v1"
            and manifest.get("accepted") is False and manifest.get("quarantined") is True
            and manifest.get("candidateModule") == CANDIDATE
            and manifest.get("challengeModule") == CHALLENGE
            and manifest.get("expectedStatementName") == STATEMENT
            and manifest.get("lean") == VERSION and manifest.get("mathlib") == MATHLIB_COMMIT
            and manifest.get("originalExportSha256") == EXPORT_SHA
            and manifest.get("automaticPromotionToAcceptedProvider") is False,
            "The manifest is not the required diagnostic-only Hu checkpoint.")
    files = manifest["files"]
    required = {"quarantine/candidate-checkpoint.json", "quarantine/original-statement.json",
                "quarantine/HuTransportedCandidate.olean", "objects/HeckeStableChallenge.olean",
                "input/authenticated.json", "interface.log", "transport.log", "lean-version.txt"}
    required.update(f"quarantine/source/{name}" for name in SOURCES)
    required.update(f"quarantine/source-configs/{name}" for name in CONFIGS)
    require(required <= files.keys(), "The checkpoint omits required object, source, or provenance hashes.")
    for relative, expected in files.items():
        require(digest(require_safe_file(work, relative)) == expected,
                f"A checkpoint file changed: {relative}")
    validate_checkpoint(read(work / "quarantine/candidate-checkpoint.json"))
    for name in SOURCES:
        require(digest(work / "quarantine/source" / name) == manifest["sourceSha256"][name],
                f"The saved source hash differs: {name}")
    for name in CONFIGS:
        require(digest(repo / name) == manifest["configurationSha256"][name]
                == digest(work / "quarantine/source-configs" / name),
                f"The stable configuration changed: {name}")
    require(digest(HERE / "HeckeStableChallenge.lean") == CHALLENGE_SHA
            == manifest["sourceSha256"]["HeckeStableChallenge.lean"],
            "The exact native challenge source changed.")
    require(digest(HERE / "ReplayOne.lean") == manifest["sourceSha256"]["ReplayOne.lean"],
            "The independent checker differs from the saved checkpoint.")
    expected_objects = {str(path.relative_to(work)) for path in object_files(work)}
    require(expected_objects <= files.keys(), "The manifest omits an object-family hash.")
    candidate_objects = {str(path.relative_to(work)) for path in (work / "quarantine").rglob("*.olean*")}
    require(candidate_objects == {name for name in expected_objects if name.startswith("quarantine/")},
            "The quarantine contains additional Lean objects.")
    return manifest


def prepare_runtime(repo, work, output):
    manifest = verify(repo, work)
    prefix = Path(capture(["lake", "env", "lean", "--print-prefix"], repo))
    lean = prefix / "bin/lean"
    require(capture([lean, "--version"], repo) == VERSION, "The continuation compiler differs.")
    require(capture(["git", "-C", repo / ".lake/packages/mathlib", "rev-parse", "HEAD"], repo)
            == MATHLIB_COMMIT, "The continuation Mathlib differs.")
    # Only the authenticated challenge object is exposed from work/objects.
    # A partially emitted provider is never an import source for this diagnosis.
    challenge_dir = output / "native-imports"
    challenge_dir.mkdir()
    for path in object_files(work):
        if path.parent == work / "objects":
            shutil.copyfile(path, challenge_dir / path.name)
    paths = [work / "quarantine", challenge_dir]
    paths.extend(sorted((repo / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env = dict(os.environ, LEAN_SYSROOT=str(prefix), LEAN_PATH=os.pathsep.join(map(str, paths)),
               ERH_BATCH_MODULE=CANDIDATE,
               ERH_BATCH_OLEAN=str(work / "quarantine" / f"{CANDIDATE}.olean"))
    write(output / "continuation-manifest.json", {
        "accepted": False, "scope": "diagnostic-only Hu continuation; no provider issuance",
        "checkpointManifestSha256": digest(work / "quarantine/hygiene-manifest.json"),
        "originalAuditCommit": manifest["auditBranchCommit"],
        "currentDriverSha256": digest(HERE / "HuNativeReplay.lean"),
        "originalDriverSha256": manifest["sourceSha256"]["HuNativeReplay.lean"],
        "lean": VERSION, "mathlib": MATHLIB_COMMIT,
    })
    return lean, env


def execute(repo, work, output, replay):
    require(output is not None, "A fresh --out directory is required.")
    output.mkdir()
    lean, env = prepare_runtime(repo, work, output)
    name = "candidate-replay" if replay else "candidate-inspection"
    log = output / f"{name}.log"
    args = [lean, "-j1", "-M12000", "--tstack=65536"]
    if replay:
        args.append(HERE / "ReplayOne.lean")
    else:
        args.extend(["--run", HERE / "HuNativeReplay.lean", "inspect-candidate",
                     work / "quarantine" / f"{CANDIDATE}.olean", output / "statement"])
    timed_out = False
    try:
        with log.open("w") as stream:
            with subprocess.Popen(["/usr/bin/time", "-v", "-o", output / f"{name}.resources.txt", *args],
                                  cwd=repo, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                  start_new_session=True) as process:
                try:
                    exit_code = process.wait(timeout=5400 if replay else 1200)
                except subprocess.TimeoutExpired:
                    # Kill the whole process group, including Lean under /usr/bin/time.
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
                    raise
    except subprocess.TimeoutExpired:
        timed_out, exit_code = True, 124
    lines = log.read_text().splitlines()
    marker = (f"KERNEL_REPLAY {CANDIDATE}" if replay else
              "HU_NATIVE_CANDIDATE_INSPECTION exact-target-match; diagnostic-only; accepted=false")
    passed = exit_code == 0 and marker in lines
    comparison = output / "statement/exact-statement.json"
    write(output / "diagnostic-result.json", {
        "accepted": False, "providerIssued": False, "phase": name,
        "exitCode": exit_code, "timedOut": timed_out, "passed": passed,
        "independentCandidateReplayPassed": passed if replay else None,
        "exactTargetAndAxiomInspectionPassed": passed if not replay else None,
        "exactComparison": read(comparison) if comparison.is_file() else None,
        "logSha256": digest(log),
    })
    if not passed:
        raise SystemExit(exit_code or 1)
    print(f"HU_NATIVE_{'CANDIDATE_REPLAY' if replay else 'CANDIDATE_INSPECTION'}_COMPLETED accepted=false")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("seal", "verify", "inspect", "replay"))
    parser.add_argument("repo", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    repo, work = args.repo.resolve(), args.work.resolve()
    if args.phase == "seal":
        seal(repo, work)
    elif args.phase == "verify":
        verify(repo, work)
        print("HU_NATIVE_QUARANTINED_CHECKPOINT_HASHES_VERIFIED")
    else:
        execute(repo, work, args.out.resolve() if args.out else None, args.phase == "replay")


if __name__ == "__main__":
    main()
