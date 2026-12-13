"""Validate reviewed conjugation/anticyclotomic source boundaries, without Lean.

Mathematical acceptance belongs to the separate hosted source-build, axiom-audit
and exact-module replay gates. This command never issues that acceptance.
"""

from __future__ import annotations

import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import re


STAGE = Path("verification/theta-conjugation-character")
ROOTS = ("Discriminant23ClassConjugation", "Discriminant23AnticyclotomicCharacter")
PRIOR_ROOTS = (
    "ThetaClassCharacterBridge", "Discriminant23ThetaCharacter",
    "Discriminant23FiniteIdeleCharacter", "Discriminant23TopologicalCharacter",
    "Discriminant23CMHeckeCharacter",
)
SOURCE_PATHS = {name: (STAGE / "source" / (name + ".lean")).as_posix() for name in ROOTS}
IMPORTS = {
    ROOTS[0]: ["Discriminant23CMHeckeCharacter", "Mathlib.RingTheory.ClassGroup.ExtendedHom"],
    ROOTS[1]: [ROOTS[0], "Lib.General.Groups.ArtinDefs"],
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PINS = {
    "theoremSourceCommit": "388230f992d2b49255e26b648716bc497be9a781",
    "leanCommit": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
    "mathlibCommit": "56a005855ea17e0b0958f73ec801ae140b0a1679",
    "grhCommit": "72fead102f663d5c7a407964a13dc0cf9d977207",
}
PROTECTED_INPUTS = {
    *(('original', 'validation/dottie-score/dedekind-mixed-theta/' + name + '.lean')
      for name in ('DedekindDiscriminant23Quadratic', 'DedekindDiscriminant23Integers',
                   'DedekindDiscriminant23NormForms', 'DedekindDiscriminant23ClassNumber')),
    *(('controls', 'verification/theta-character-bridge/source/' + name + '.lean')
      for name in PRIOR_ROOTS[:3]),
    ('controls', 'verification/theta-topological-character/source/Discriminant23TopologicalCharacter.lean'),
    ('controls', 'verification/theta-cm-character/source/Discriminant23CMHeckeCharacter.lean'),
}


def fingerprint(path: Path) -> dict:
    data = path.read_bytes()
    return {"sha256": sha256(data).hexdigest(), "bytes": len(data),
            "gitBlob": sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def checked_path(root: Path, relative: str | Path) -> Path:
    root, relative = root.absolute(), Path(relative)
    if relative.is_absolute() or ".." in relative.parts:
        raise ValueError("Source path escapes its declared owner.")
    path = root / relative
    if any(parent.is_symlink() for parent in (path, *path.parents)):
        raise ValueError("Symlinked source files or parent directories are forbidden.")
    if not path.is_file():
        raise ValueError("Required source file is missing: " + str(path))
    return path


def validate(changes: Path, original: Path, controls: Path) -> dict:
    manifest_path = checked_path(changes, STAGE / "stage.json")
    manifest = json.loads(manifest_path.read_text())
    if (type(manifest.get("schemaVersion")) is not int or manifest["schemaVersion"] != 1
            or manifest.get("stage") != "Discriminant23ConjugationCharacter"):
        raise ValueError("Unexpected conjugation-character stage identity.")
    if any(manifest.get(key) != value for key, value in PINS.items()):
        raise ValueError("A pinned mathematical source or compiler identity changed.")
    if (manifest.get("status") != "source-prepared-awaiting-hosted-compiler-and-independent-replay"
            or manifest.get("kernelVerificationPerformed") is not False
            or manifest.get("theoremAcceptanceIssued") is not False):
        raise ValueError("A source check cannot claim theorem acceptance.")
    axioms = manifest.get("allowedAxioms", [])
    if not isinstance(axioms, list) or len(axioms) != 3 or set(axioms) != AXIOMS:
        raise ValueError("The foundational axiom policy changed.")
    if (manifest.get("roots") != list(ROOTS)
            or manifest.get("freshIndependentReplayRoots") != list(ROOTS)
            or manifest.get("newModuleSources") != SOURCE_PATHS):
        raise ValueError("Both exact new modules must be owned, built, and replayed.")
    policy = manifest.get("rebuildPolicy", {})
    if (policy.get("mode") != "full-clean-selected-source-closure"
            or policy.get("restoreAcceptedProjectObjects") is not False
            or policy.get("reusePriorTheoremAcceptance") is not False
            or policy.get("includeMathlibSourceDependencies") is not True
            or policy.get("consumeRunningCampaignArtifacts") is not False
            or policy.get("executionEnvironment") != "GitHub Actions only"):
        raise ValueError("A separate full clean source rebuild is required.")

    owners = {"original": original, "controls": controls}
    inputs, protected = manifest.get("protectedInputs", []), {}
    if ({(entry.get("owner"), entry.get("path")) for entry in inputs} != PROTECTED_INPUTS
            or len(inputs) != len(PROTECTED_INPUTS)):
        raise ValueError("All nine exact original arithmetic and prior adapter inputs are required.")
    for entry in inputs:
        key = entry["owner"] + ":" + entry["path"]
        actual = fingerprint(checked_path(owners[entry["owner"]], entry["path"]))
        if actual != entry.get("fingerprint"):
            raise ValueError("A pinned arithmetic or adapter source changed: " + key)
        protected[key] = actual

    stages = manifest.get("stages", [])
    if not isinstance(stages, list) or [entry.get("stage") for entry in stages] != list(ROOTS):
        raise ValueError("The arithmetic and character stages must retain their exact order.")
    source_reports, all_targets = {}, []
    for index, entry in enumerate(stages):
        module = ROOTS[index]
        if entry.get("root") != module or entry.get("source") != SOURCE_PATHS[module]:
            raise ValueError("A new stage has a substituted source owner or replay root.")
        source = checked_path(changes, SOURCE_PATHS[module])
        actual = fingerprint(source)
        if actual != entry.get("sourceFingerprint"):
            raise ValueError("The reviewed new source changed: " + module)
        text = source.read_text()
        imports = []
        for line in text.splitlines():
            if re.match(r"\s*(?:(?:public|private|meta)\s+)*import\b", line):
                match = re.fullmatch(r"import ([A-Za-z0-9_.']+)", line)
                if match is None:
                    raise ValueError("Unsupported import syntax in reviewed source: " + module)
                imports.append(match.group(1))
        if imports != IMPORTS[module] or imports != entry.get("imports"):
            raise ValueError("The exact reviewed imports changed: " + module)
        if (re.search(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe)\s+)*"
                      r"(?:axiom|opaque|constant|variable|variables)\b", text)
                or re.search(r"\b(?:sorry|admit|native_decide)\b", text)):
            raise ValueError("The concrete sources cannot introduce admissions or global assumptions.")
        if re.findall(r"(?m)^namespace\s+(\S+)", text) != ["FieldTarget"]:
            raise ValueError("All targets must retain the original FieldTarget namespace.")
        declarations = re.findall(
            r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable)\s+)*"
            r"(def|theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)", text)
        targets = ["FieldTarget." + name for _, name in declarations]
        definitions = ["FieldTarget." + name for kind, name in declarations if kind == "def"]
        if not targets or targets != entry.get("targets"):
            raise ValueError("Every new declaration must occur in the exact target inventory.")
        if definitions != entry.get("printDefinitions"):
            raise ValueError("Every new public construction must be printed.")
        all_targets.extend(targets)
        source_reports[module] = {"source": SOURCE_PATHS[module], "fingerprint": actual,
                                  "imports": imports, "targets": targets, "printDefinitions": definitions}
    if len(all_targets) != len(set(all_targets)):
        raise ValueError("New declaration names must be unique across both stages.")
    expected_integration = {
        "driver": "verification/theta-topological-character/run_fresh.py",
        "orderedRoots": [*PRIOR_ROOTS, *ROOTS], "precedingTargetCount": 69,
        "newTargetCount": len(all_targets), "totalTargetCount": 69 + len(all_targets),
        "independentRootReplayCount": 7,
    }
    if manifest.get("integration") != expected_integration:
        raise ValueError("The future integration must retain all 69 preceding targets and seven exact root replays.")
    return {"schemaVersion": 1, "stage": manifest["stage"], "sourceChecksPassed": True,
            "kernelVerificationPerformed": False, "theoremAcceptanceIssued": False,
            "sources": source_reports, "protectedSources": protected,
            "manifest": fingerprint(manifest_path), "rebuildPolicy": policy,
            "integration": expected_integration}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("changes", "original", "controls"):
        parser.add_argument("--" + option, type=Path, required=True)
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
