"""Materialize an isolated Hu control directory with one reviewed driver change.

Every original control file is authenticated before copying. The original
kernel/provider scripts and native public statement remain byte-identical.
This script records provenance and source guards; it cannot accept a theorem.
"""

import argparse
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import shutil
import subprocess


BASELINE_COMMIT = "bdf089653059697660553312327173ffc680f8df"
ORIGINAL_ROOT = "verification/hu-native"
REPAIR_ROOT = "verification/hu-memory-repair"
DRIVER = "HuNativeReplay.lean"
CONFIGURATIONS = {
    "lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lakefile.toml": "d42a54f2b6c4682f1c81ef4f5056447c3fb1553cd70902c022ed4ad58fa98e7f",
    "lake-manifest.json": "3cb1f8cd0b6af6bf1a5f7c9d11f5dd726eaf6cf2c23c5218db431f9f29037ac5",
}
PROTECTED = {
    "run-native-provider.sh": "2068bcc4a0ba903d3d254e4e045d8cb6641649685aaf416c08a29037f3ce11d3",
    "run-transfer.sh": "ae7a88f45e2ab0fc152b56e368659f6103f927e5d6c68e91050244e57e09cb1b",
    "fetch_hygiene_inputs.py": "e6b63c6815d2c577c77121b382c1fbdb6debf59099a17710beca55c20555a3b8",
    "HuNativeReplay.lean": "9ee4631deb12d7745b29a6e46151cb67f0e1fecc5055af820867844dc78281bb",
    "hygiene_checkpoint.py": "18a0339c66cacc9f74427a68348465bbeaf6b480d21198be436a53789e97f8f8",
    "HYGIENE.md": "99fe4bba83d0383aacb6f76367f5dc0c1f01a101e0fe32d697028b89f7376e09",
    "AxiomDedekindStableChallenge.lean": "edfaa2f7bb7e8ec42565b30ce8add022f2396d281d3a9f980d5ad6f758ee3c46",
    "ReplayOne.lean": "a5d176344f37d521dc43b7d467406db7fb14da58b8b00d92a88ba210e33f903a",
    "HeckeSevenEighthsSolution.lean": "8a850159a4f7211ae72a8db895d0315e3148afc641c39793b686a0162976a001",
    "HeckeStableChallenge.lean": "0d42698e5a89be15ed15ca0eb76d4300f7d82a18ee85b5327bcfcb92125c5a55",
    "native_gate.py": "db854883c2ab5e3282ead2d0857c7ce66ed8dd9f269acc7c5e4543963d2b6287",
    "tests/test_hygiene_checkpoint.py": "ddf7587768ed5089f67ad8f6eb2e9fcc1e947389d085b607a7278311db73ccc6",
    "DedekindZetaZeroFree/Main.lean": "1b8277c90d289d3b15d4ef06341cdb42fa4439b61245892f1499486bab4c7e7c",
}
REPLAY = "private def replayProof (source target : System.FilePath) : IO Unit := do\n"
BOUNDARY = "-- MEMORY_REPAIR_BOUNDARY: every earlier trust/selection/checking definition is unchanged.\n"
KERNEL_START = '  saveReplayStatus "kernel-replay-started" false false\n'
DISPATCH = "\ndef run : List String → IO Unit\n"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as source:
        return file_digest(source, "sha256").hexdigest()


def exact_slice(text, start, end):
    require(text.count(start) == 1 and text.count(end) == 1,
            f"The protected source delimiters are missing or ambiguous: {start!r}")
    return text[text.index(start):text.index(end)]


def check_source_guards(original, revised):
    """Compare actual old/new source, not a collection of success-marker strings."""
    require(original.count(REPLAY) == 1 and revised.count(BOUNDARY) == 1,
            "The memory-repair boundary is missing or ambiguous.")
    prefix = original[:original.index(REPLAY)]
    require(revised[:revised.index(BOUNDARY)] == prefix,
            "An original helper, closure, constructor, root-identity, exact-type, or axiom gate changed.")

    # Preparation must execute exactly the same full-archive checks/selection.
    start = "  let base ← nativeEnvironment true\n"
    stop = "  saveStatementInput exported.constMap env moved quarantine\n"
    original_preparation = original[original.index(start):original.index(stop) + len(stop)]
    require(revised.count(start) == 1 and revised.count(stop) == 1,
            "The original preparation block is missing or ambiguous.")
    new_preparation = revised[revised.index(start):revised.index(stop) + len(stop)]
    new_preparation = new_preparation.replace(
        '  memorySnapshot "native-environment-loaded" originalCount 0 originalCount 0\n', "")
    require(new_preparation == original_preparation,
            "The original full-archive preparation or closure selection changed.")

    # The only post-kernel changes are the exact original witness container,
    # previously captured scalar counts, and one resource-only observation.
    old_tail = exact_slice(original, KERNEL_START, DISPATCH)
    new_tail = exact_slice(revised, KERNEL_START, DISPATCH)
    expected_tail = old_tail.replace("exported.constMap", "originals")
    expected_tail = expected_tail.replace("selected.size", "selectedCount").replace("moved.size", "movedCount")
    expected_tail = expected_tail.replace(
        '  saveReplayStatus "kernel-replay-completed" true false\n',
        '  saveReplayStatus "kernel-replay-completed" true false\n'
        '  memorySnapshot "kernel-replay-completed" originalCount selectedCount 0 selectedCount\n')
    require(new_tail == expected_tail,
            "Kernel replay or the post-replay helper/identity/candidate/type/axiom/provider-object gates changed.")

    original_dispatch = original[original.index(DISPATCH):]
    new_dispatch = revised[revised.index(DISPATCH):]
    expected_dispatch = original_dispatch.replace(
        '  | ["smoke"] => IO.println "HU_NATIVE_DRIVER_OK"\n',
        '  | ["smoke"] => do\n    memoryRepairSmoke\n    IO.println "HU_NATIVE_DRIVER_OK"\n')
    require(new_dispatch == expected_dispatch,
            "An existing interface/proof/candidate command changed outside the smoke extension.")
    require('@[noinline] private def prepareReplay' in revised
            and '@[noinline] private def consumeRelocation' in revised,
            "The real memory-lifetime function boundaries are absent.")
    return {
        "unchangedGatePrefixSha256": sha256(prefix.encode()).hexdigest(),
        "unchangedFullArchivePreparationSha256": sha256(original_preparation.encode()).hexdigest(),
        "originalKernelAndPostGateBlockSha256": sha256(old_tail.encode()).hexdigest(),
        "effectiveKernelAndPostGateBlockSha256": sha256(new_tail.encode()).hexdigest(),
        "allowedPostGateChanges": ["exact original witness container", "captured counts", "resource observation"],
        "originalOneShotKernelReplayUnchanged": True,
        "exactNativeStatementAndAcceptanceGatesUnchanged": True,
    }


def checked_file(root, relative):
    path = root / relative
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root.resolve()),
            f"Missing or unsafe source file: {relative}")
    return path


def check_configurations(repo):
    for name, expected in CONFIGURATIONS.items():
        path = checked_file(repo, name)
        require(digest(path) == expected,
                f"The stable configuration differs from the original replay baseline: {name}")
    return dict(CONFIGURATIONS)


def materialize(original_root, replacement, output, evidence, metadata):
    require(not output.exists(), "The effective control directory must be new.")
    require(not evidence.exists(), "The source provenance directory must be new.")
    require(replacement.is_file() and not replacement.is_symlink(), "Missing or unsafe repaired driver.")
    require(set(metadata) <= {"auditBranchCommit", "runId", "runAttempt", "materializerSha256"},
            "Run metadata cannot replace source/acceptance facts.")
    paths = {}
    for relative, expected in PROTECTED.items():
        path = checked_file(original_root, relative)
        require(digest(path) == expected, f"The original control source differs from the fixed baseline: {relative}")
        paths[relative] = path
    guards = check_source_guards(paths[DRIVER].read_text(encoding="utf-8"),
                                 replacement.read_text(encoding="utf-8"))
    output.mkdir(parents=True)
    evidence.mkdir(parents=True)
    files = {}
    for relative, original in paths.items():
        chosen = replacement if relative == DRIVER else original
        target = output / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(chosen, target)
        original_copy = evidence / "original-control" / relative
        original_copy.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, original_copy)
        require(digest(original_copy) == PROTECTED[relative],
                f"The saved original source changed during copying: {relative}")
        effective_copy = evidence / "effective-control" / relative
        effective_copy.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(target, effective_copy)
        expected_effective = digest(replacement) if relative == DRIVER else PROTECTED[relative]
        require(digest(target) == expected_effective == digest(effective_copy),
                f"The effective control copy changed: {relative}")
        files[relative] = {
            "originalRepositoryPath": f"{ORIGINAL_ROOT}/{relative}",
            "originalSha256": PROTECTED[relative],
            "effectiveRepositorySourcePath": f"{REPAIR_ROOT}/{DRIVER}" if relative == DRIVER else f"{ORIGINAL_ROOT}/{relative}",
            "effectivePath": str(target.resolve()),
            "effectiveSha256": expected_effective,
            "changed": relative == DRIVER,
        }
    receipt = {
        "schema": "hu-memory-control-v1", "accepted": False,
        "scope": "Isolated source materialization and memory repair; no theorem or provider acceptance",
        "baselineCommit": BASELINE_COMMIT,
        "originalRoot": ORIGINAL_ROOT, "effectiveRoot": str(output.resolve()),
        "onlyChangedControlFile": DRIVER, "files": files, "sourceGuards": guards,
        "providerMustRunOriginalIssueGate": True,
        "partialConstructionCannotResumeOrAcceptProof": True,
        **metadata,
    }
    (evidence / "control-provenance.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("evidence", type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve()
    commit = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
    require(commit == os.environ["GITHUB_SHA"], "The checkout differs from the requested workflow commit.")
    replacement = checked_file(repo / REPAIR_ROOT, DRIVER)
    evidence = args.evidence.resolve()
    configs = check_configurations(repo)
    materialize(repo / ORIGINAL_ROOT, replacement, args.output.resolve(), evidence, {
        "auditBranchCommit": commit, "runId": os.environ["GITHUB_RUN_ID"],
        "runAttempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "materializerSha256": digest(Path(__file__)),
    })
    for name, expected in configs.items():
        original = checked_file(repo, name)
        shutil.copyfile(original, evidence / name)
        require(digest(evidence / name) == expected,
                f"The configuration changed during provenance copying: {name}")
    (evidence / "configuration-hashes.json").write_text(json.dumps(configs, indent=2) + "\n", encoding="utf-8")
    print("HU_MEMORY_CONTROL_AUTHENTICATED")


if __name__ == "__main__":
    main()
