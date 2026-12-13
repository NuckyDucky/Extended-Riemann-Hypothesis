"""Check only the source boundary of the discriminant-23 CM/Hecke adapter.

This command neither executes Lean nor accepts a mathematical declaration.
The separate hosted lane must rebuild the selected source closure and audit
and replay the exact newly emitted module before it can issue acceptance.
"""

from __future__ import annotations

import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import re


STAGE = Path("verification/theta-cm-character")
MODULE = "Discriminant23CMHeckeCharacter"
SOURCE = STAGE / "source" / (MODULE + ".lean")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORTS = ["Discriminant23TopologicalCharacter", "Mathlib.NumberTheory.NumberField.CMField"]
PROTECTED_INPUTS = {
    ("original", "validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Quadratic.lean"),
    ("original", "validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23Integers.lean"),
    ("controls", "verification/theta-character-bridge/source/ThetaClassCharacterBridge.lean"),
    ("controls", "verification/theta-character-bridge/source/Discriminant23ThetaCharacter.lean"),
    ("controls", "verification/theta-character-bridge/source/Discriminant23FiniteIdeleCharacter.lean"),
    ("controls", "verification/theta-topological-character/source/Discriminant23TopologicalCharacter.lean"),
}
INTEGRATION = {
    "driver": "verification/theta-topological-character/run_fresh.py",
    "orderedRoots": ["ThetaClassCharacterBridge", "Discriminant23ThetaCharacter",
                     "Discriminant23FiniteIdeleCharacter", "Discriminant23TopologicalCharacter",
                     "Discriminant23CMHeckeCharacter"],
    "precedingTargetCount": 58,
    "newTargetCount": 11,
    "totalTargetCount": 69,
    "independentRootReplayCount": 5,
}


def fingerprint(path: Path) -> dict:
    data = path.read_bytes()
    return {"sha256": sha256(data).hexdigest(), "bytes": len(data),
            "gitBlob": sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def checked_path(root: Path, relative: str | Path) -> Path:
    root = root.absolute()
    relative = Path(relative)
    if relative.is_absolute() or ".." in relative.parts:
        raise ValueError("Source path escapes its declared owner.")
    path = root / relative
    if any(p.is_symlink() for p in (path, *path.parents)):
        raise ValueError("Symlinked source files or parent directories are forbidden.")
    if not path.is_file():
        raise ValueError("Required source file is missing: " + str(path))
    return path


def validate(changes: Path, original: Path, controls: Path) -> dict:
    manifest_path = checked_path(changes, STAGE / "stage.json")
    manifest = json.loads(manifest_path.read_text())
    if manifest.get("schemaVersion") != 1 or manifest.get("stage") != MODULE:
        raise ValueError("Unexpected CM-character stage identity.")
    if (manifest.get("roots") != [MODULE]
            or manifest.get("freshIndependentReplayRoots") != [MODULE]
            or manifest.get("newModuleSources") != {MODULE: SOURCE.as_posix()}):
        raise ValueError("The exact new module must be owned, built, and replayed.")
    if set(manifest.get("allowedAxioms", [])) != AXIOMS:
        raise ValueError("The foundational axiom policy changed.")
    if manifest.get("status") != "source-prepared-awaiting-hosted-compiler-and-independent-replay":
        raise ValueError("A source check cannot claim theorem acceptance.")
    if manifest.get("integration") != INTEGRATION:
        raise ValueError("The future integration must retain 69 targets and five exact root replays.")
    policy = manifest.get("rebuildPolicy", {})
    if (policy.get("mode") != "full-clean-selected-source-closure"
            or policy.get("restoreAcceptedProjectObjects") is not False
            or policy.get("reusePriorTheoremAcceptance") is not False
            or policy.get("includeMathlibSourceDependencies") is not True
            or policy.get("consumeRunningCampaignArtifacts") is not False):
        raise ValueError("A separate full clean source rebuild is required.")
    owners = {"original": original, "controls": controls}
    protected = {}
    inputs = manifest.get("protectedInputs", [])
    if {(entry.get("owner"), entry.get("path")) for entry in inputs} != PROTECTED_INPUTS:
        raise ValueError("Every original arithmetic and prior adapter source must be protected.")
    for entry in inputs:
        key = entry["owner"] + ":" + entry["path"]
        if key in protected:
            raise ValueError("A protected source owner is duplicated.")
        actual = fingerprint(checked_path(owners[entry["owner"]], entry["path"]))
        if actual != entry["fingerprint"]:
            raise ValueError("A pinned arithmetic or adapter source changed: " + key)
        protected[key] = actual
    source = checked_path(changes, SOURCE)
    source_fingerprint = fingerprint(source)
    if source_fingerprint != manifest.get("newSourceFingerprint"):
        raise ValueError("The reviewed new source changed.")
    text = source.read_text()
    if re.findall(r"(?m)^import\s+([A-Za-z0-9_.']+)\s*$", text) != IMPORTS:
        raise ValueError("The exact reviewed imports changed.")
    if (re.search(r"(?m)^\s*(?:axiom|opaque|variable|variables)\s+", text)
            or re.search(r"\b(?:sorry|admit|native_decide)\b", text)):
        raise ValueError("The concrete adapter cannot introduce admissions or global assumptions.")
    if re.findall(r"(?m)^namespace\s+(\S+)", text) != ["FieldTarget"]:
        raise ValueError("All targets must retain the original FieldTarget namespace.")
    declarations = re.findall(r"(?m)^(def|theorem)\s+([A-Za-z_][A-Za-z0-9_']*)", text)
    targets = ["FieldTarget." + name for _, name in declarations]
    definitions = ["FieldTarget." + name for kind, name in declarations if kind == "def"]
    if len(set(targets)) != len(targets) or targets != manifest.get("targets"):
        raise ValueError("Every declaration must occur exactly once in the audit target list.")
    if definitions != manifest.get("printDefinitions"):
        raise ValueError("The CM type and actual Hecke character must both be printed.")
    return {"schemaVersion": 1, "stage": MODULE, "sourceChecksPassed": True,
            "kernelVerificationPerformed": False, "theoremAcceptanceIssued": False,
            "newSource": {SOURCE.as_posix(): source_fingerprint},
            "protectedSources": protected, "targets": targets,
            "manifest": fingerprint(manifest_path), "rebuildPolicy": policy}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--changes", type=Path, required=True)
    parser.add_argument("--original", type=Path, required=True)
    parser.add_argument("--controls", type=Path, required=True)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    result = validate(args.changes, args.original, args.controls)
    encoded = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(encoded)
    print(encoded, end="")


if __name__ == "__main__":
    main()
