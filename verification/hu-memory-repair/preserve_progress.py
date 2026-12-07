"""Hash Hu resource/selection evidence without treating partial work as a proof.

When the original driver actually produced its post-kernel candidate checkpoint,
copy these observations into quarantine before the unchanged candidate sealer.
Otherwise keep them only as nonresumable diagnostics of the failed attempt.
"""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import shutil


def digest(path):
    with path.open("rb") as source:
        return file_digest(source, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def name_count(path):
    names = set()
    count = 0
    with path.open(encoding="utf-8") as source:
        for line in source:
            value = json.loads(line)
            if not isinstance(value, str) or not value or value in names:
                raise ValueError(f"The recorded name set contains an invalid or repeated name: {path.name}")
            names.add(value)
            count += 1
    return count


def preserve(work, output):
    output.parent.mkdir(parents=True, exist_ok=True)
    if output.exists():
        raise ValueError("The progress evidence seal must be new.")
    diagnostics = work / "diagnostics"
    paths = []
    if diagnostics.is_dir():
        paths.extend(sorted(diagnostics.glob("memory-*.json")))
        paths.extend(diagnostics / name for name in (
            "selected-original-names.jsonl", "relocated-original-names.jsonl",
            "relocation-selection.json", "original-witness-capsule.json", "replay-status.json")
            if (diagnostics / name).is_file())
    files = {}
    for path in paths:
        if path.is_symlink() or not path.is_file() or not path.resolve().is_relative_to(work.resolve()):
            raise ValueError(f"Unsafe memory observation: {path}")
        files[str(path.relative_to(work))] = {"sha256": digest(path), "bytes": path.stat().st_size}
    validation = {"completed": False, "status": "selection-snapshot-not-reached"}
    selection = diagnostics / "relocation-selection.json"
    if selection.is_file():
        try:
            counts = read(selection)
            selected = name_count(diagnostics / "selected-original-names.jsonl")
            moved = name_count(diagnostics / "relocated-original-names.jsonl")
            if (counts.get("accepted") is not False
                    or type(counts.get("selectedDeclarations")) is not int
                    or type(counts.get("relocatedNames")) is not int
                    or counts["selectedDeclarations"] != selected
                    or counts["relocatedNames"] != moved):
                raise ValueError("The recorded selection counts do not equal the exact unique name sets.")
            validation = {"completed": True, "status": "exact-recorded-name-counts-verified",
                          "selectedDeclarations": selected, "relocatedNames": moved,
                          "order": "original HashMap/NameSet iteration order; not a sorted cross-run canonicalization"}
        except (OSError, UnicodeError, ValueError, KeyError, TypeError) as error:
            validation = {"completed": False, "status": "incomplete-or-invalid-selection-observation",
                          "error": str(error)}
    candidate_checkpoint = work / "quarantine/candidate-checkpoint.json"
    candidate_binding = {"completed": False, "status": "candidate-not-produced"}
    if candidate_checkpoint.is_file():
        try:
            if candidate_checkpoint.is_symlink():
                raise ValueError("The candidate checkpoint is a symlink.")
            checkpoint = read(candidate_checkpoint)
            if (validation["completed"] is not True
                    or type(checkpoint.get("selectedDeclarations")) is not int
                    or type(checkpoint.get("relocatedDeclarations")) is not int
                    or checkpoint["selectedDeclarations"] != validation["selectedDeclarations"]
                    or checkpoint["relocatedDeclarations"] != validation["relocatedNames"]):
                raise ValueError("Candidate selection counts differ from complete recorded name observations.")
            candidate_binding = {"completed": True, "status": "candidate-selection-counts-match",
                                 "candidateCheckpointSha256": digest(candidate_checkpoint)}
        except (OSError, UnicodeError, ValueError, KeyError, TypeError) as error:
            candidate_binding = {"completed": False, "status": "incomplete-or-different-candidate-counts",
                                 "error": str(error)}
    report = {
        "schema": "hu-memory-evidence-v1", "accepted": False,
        "scope": "Resource and exact recorded selection observations only; no mathematical acceptance",
        "partialConstructionCannotResumeOrAcceptProof": True,
        "candidateCheckpointFilePresent": candidate_checkpoint.is_file(),
        "candidateValidityEstablishedHere": False,
        "observedFiles": files, "selectionNameValidation": validation,
        "candidateObservationBinding": candidate_binding,
    }
    output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if candidate_checkpoint.is_file():
        # The original hygiene_checkpoint.py still validates the candidate's
        # exact post-kernel/identity/helper/anchor status and every object hash.
        if candidate_binding["completed"] is not True:
            raise ValueError("A candidate exists but its exact recorded selection evidence is incomplete or different.")
        target = work / "quarantine/memory-evidence"
        target.mkdir()
        for path in paths:
            copied = target / path.name
            shutil.copyfile(path, copied)
            if digest(copied) != files[str(path.relative_to(work))]["sha256"]:
                raise ValueError("A copied memory observation changed.")
        shutil.copyfile(output, target / "memory-evidence-seal.json")
    print("HU_MEMORY_OBSERVATIONS_PRESERVED accepted=false")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    preserve(args.work.resolve(), args.output.resolve())


if __name__ == "__main__":
    main()
