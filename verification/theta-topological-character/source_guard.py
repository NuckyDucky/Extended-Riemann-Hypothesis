"""Validate the topological theta stage's source boundary before a hosted build.

This check does not run Lean or accept any theorem.  The common full-rebuild
runner must separately compile every selected source dependency, audit all
listed declarations, and independently replay the newly emitted root.
"""

from __future__ import annotations

import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import re


RELATIVE_STAGE = Path("verification/theta-topological-character")
ROOT = "Discriminant23TopologicalCharacter"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_IMPORTS = (
    "Discriminant23FiniteIdeleCharacter",
    "Mathlib.Topology.LocallyConstant.Basic",
)


def fingerprint(path: Path) -> dict:
    data = path.read_bytes()
    return {
        "sha256": sha256(data).hexdigest(),
        "gitBlob": sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "bytes": len(data),
    }


def validate(changes: Path, base: Path | None = None) -> dict:
    changes = changes.resolve()
    base = (base or changes).resolve()
    directory = changes / RELATIVE_STAGE
    manifest = json.loads((directory / "stage.json").read_text())
    if manifest.get("schemaVersion") != 1 or manifest.get("stage") != ROOT:
        raise ValueError("Unexpected topological-character stage identity.")
    if manifest.get("roots") != [ROOT] or manifest.get("freshIndependentReplayRoots") != [ROOT]:
        raise ValueError("The exact new root must be both built and independently replayed.")
    if set(manifest.get("allowedAxioms", [])) != ALLOWED_AXIOMS:
        raise ValueError("The foundational axiom policy changed.")
    policy = manifest.get("rebuildPolicy", {})
    if (policy.get("mode") != "full-clean-selected-source-closure"
            or policy.get("restoreAcceptedProjectObjects") is not False
            or policy.get("reusePriorTheoremAcceptance") is not False
            or policy.get("includeMathlibSourceDependencies") is not True):
        raise ValueError("This stage requires the user's full clean source rebuild.")
    protected = {}
    for key in ("protectedAcceptedSources", "protectedAuditImplementation"):
        entries = manifest.get(key, {})
        if not entries:
            raise ValueError(f"Missing protected source group: {key}")
        for relative, expected in entries.items():
            path = (base / relative).resolve()
            if not path.is_relative_to(base):
                raise ValueError("Protected source path escapes the base checkout.")
            actual = fingerprint(path)
            if actual != expected:
                raise ValueError(f"An accepted input or inherited audit implementation changed: {relative}")
            protected[relative] = actual
    expected_source = str(RELATIVE_STAGE / "source" / f"{ROOT}.lean")
    if manifest.get("newModuleSources") != {ROOT: expected_source}:
        raise ValueError("The new root must have exactly its declared source owner.")
    source = changes / expected_source
    text = source.read_text()
    imports = tuple(re.findall(r"(?m)^import\s+([A-Za-z0-9_.']+)\s*$", text))
    if imports != EXPECTED_IMPORTS:
        raise ValueError("The narrowly scoped character imports changed.")
    if re.search(r"(?m)^\s*(?:axiom|opaque)\s+", text) or re.search(r"\b(?:sorry|admit|native_decide)\b", text):
        raise ValueError("An admission, new axiom, opaque declaration, or native_decide is not allowed.")
    if re.findall(r"(?m)^namespace\s+(\S+)", text) != ["FieldTarget"]:
        raise ValueError("All audited public declarations must use the actual FieldTarget namespace.")
    declarations = re.findall(r"(?m)^(def|theorem)\s+([A-Za-z_][A-Za-z0-9_']*)", text)
    actual_targets = ["FieldTarget." + name for _, name in declarations]
    if len(actual_targets) != len(set(actual_targets)) or manifest.get("targets") != actual_targets:
        raise ValueError("Every public definition/theorem must occur exactly once in the exact target list.")
    definitions = ["FieldTarget." + name for kind, name in declarations if kind == "def"]
    if manifest.get("printDefinitions") != definitions:
        raise ValueError("Every new construction definition must be printed for review.")
    return {
        "schemaVersion": 1,
        "sourceChecksPassed": True,
        "kernelVerificationPerformed": False,
        "theoremAcceptanceIssued": False,
        "stage": ROOT,
        "newSource": {expected_source: fingerprint(source)},
        "protectedSources": protected,
        "manifest": fingerprint(directory / "stage.json"),
        "targets": actual_targets,
        "printDefinitions": definitions,
        "rebuildPolicy": policy,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--changes", type=Path, required=True)
    parser.add_argument("--base-root", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    result = validate(args.changes, args.base_root)
    encoded = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(encoded)
    print(encoded, end="")


if __name__ == "__main__":
    main()
