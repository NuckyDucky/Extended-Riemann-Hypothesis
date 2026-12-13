"""Assemble the exact source-bound verifier input without modifying checkouts.

The original Hu candidate verifier pins configuration files from the original
proof-source commit and protected helper files added in a later control commit.
Both sets are checked byte-for-byte before being copied into a separate
read-only *evidence input* directory. This is not represented as one historical
Git checkout and does not replace any original verifier.
"""
from __future__ import annotations

import argparse
from hashlib import file_digest
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess

PINNED_PROOF_COMMIT = "388230f992d2b49255e26b648716bc497be9a781"


def load_verifier(control):
    path = control / "verification/hu-declaration-probe/candidate_inputs.py"
    spec = importlib.util.spec_from_file_location("dottie_pinned_candidate_inputs", path)
    if spec is None or spec.loader is None:
        raise ValueError("Missing exact candidate input verifier")
    import sys
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def compose(control, mathematical, output):
    control, mathematical, output = (Path(p).resolve() for p in (control, mathematical, output))
    if output.exists():
        raise ValueError("Candidate verifier input must start in an absent directory")
    actual = subprocess.check_output(["git", "-C", str(mathematical), "rev-parse", "HEAD"],
                                     text=True).strip()
    if actual != PINNED_PROOF_COMMIT:
        raise ValueError("Mathematical source is not the fixed original proof commit")
    # CI can check out the pinned mathematical repository *inside* the
    # controls workspace. Their Git worktrees must still be genuinely distinct.
    control_git = subprocess.check_output(
        ["git", "-C", str(control), "rev-parse", "--show-toplevel"], text=True).strip()
    mathematical_git = subprocess.check_output(
        ["git", "-C", str(mathematical), "rev-parse", "--show-toplevel"], text=True).strip()
    if control == mathematical or control_git == mathematical_git:
        raise ValueError("Verifier input checkouts must be separate Git worktrees")
    source = load_verifier(control)
    config = {name: digest(mathematical / name) for name in source.CONFIGURATIONS}
    protected = {name: digest(control / "verification/hu-native" / name)
                 for name in source.PROTECTED}
    if config != source.CONFIGURATIONS or protected != source.PROTECTED:
        raise ValueError("Protected Hu source bytes or original proof configuration differ")
    output.mkdir(parents=True)
    for name in source.CONFIGURATIONS:
        shutil.copyfile(mathematical / name, output / name)
    folder = output / "verification/hu-native"
    folder.mkdir(parents=True)
    for name in source.PROTECTED:
        source_file = control / "verification/hu-native" / name
        destination = folder / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source_file, destination)
    source.verify_sources(output)
    receipt = {
        "schema": "dottie-hu-original-control-auth-root-v1",
        "accepted": False,
        "proofSourceCommit": PINNED_PROOF_COMMIT,
        "proofConfigurationSHA256": config,
        "protectedControlSourceSHA256": protected,
        "sourcesCopiedByHashNotByUnverifiedCheckout": True,
        "originalVerifierUnchanged": True,
        "huNativeIssuerInvoked": False,
    }
    (output / "source-boundary.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print("DOTTIE_HU_AUTH_ROOT_ORIGINAL_CONFIG_AND_PROTECTED_CHECKERS_PASS")
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", type=Path, required=True)
    parser.add_argument("--mathematical", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    compose(args.control, args.mathematical, args.output)
