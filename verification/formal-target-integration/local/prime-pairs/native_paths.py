"""Materialize a read-only snapshot for the two disjoint New module trees."""
import hashlib
from pathlib import Path
import shutil


def sha(file):
    h = hashlib.sha256()
    with file.open("rb") as stream:
        for part in iter(lambda: stream.read(2**20), b""):
            h.update(part)
    return h.hexdigest()


def merge_new(root, dest):
    results = root / "RESULTS"
    main = results / "step5-cylinder-trajectory-20261210/supplier-packet/objects"
    defs = results / "step5-liu-split-rewrite-20261210/integrated-final/objects"
    refs = {"New/Main.olean": "e501742e3f8aee02319dfee1a7240b5b2cea277231fee7bf78d7f63872cb80bd",
            "New/Analytic/Defs.olean": "f98b039e181d70eaab62d01f849ce119356fc4795733359b557d3326bf763e69"}
    if (dest / "New").exists():
        raise FileExistsError(dest)
    report = {}
    for base in (main, defs):
        for file in sorted((base / "New").rglob("*")):
            if not file.is_file():
                continue
            name = file.relative_to(base).as_posix()
            target = dest / name
            value = sha(file)
            if name in report and report[name] != value:
                raise ValueError(f"Conflicting checkpoints for {name}")
            if name not in report:
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(file, target)
            if sha(target) != value:
                raise ValueError(f"Invalid checkpoint copy {name}")
            report[name] = value
    for key, val in refs.items():
        if report.get(key) != val:
            raise ValueError(f"Checkpoint SHA-256 mismatch for {key}")
    print("Verified merged New namespace", len(report), "files", flush=True)
    return report
