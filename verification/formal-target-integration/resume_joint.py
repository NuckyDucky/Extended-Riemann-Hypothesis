"""Resume the exact interrupted combined-source build, never accept proofs.

The existing pinned compilation driver retains all original checks. This
adapter authenticates both original artifacts, regenerates the identical Lake
graph in the original source checkout, and restores exactly the recorded files
before Lake decides which build tasks are stale.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import sys
import tempfile
import zipfile

REPO_NAME = "NuckyDucky/Extended-Riemann-Hypothesis"
SOURCE = "05aebd26dde1e5063f34f7e7011fb06146e009da"
RUN = 47999285553
ARTIFACTS = {
    "diagnostic": (16161811152, "erh-joint-compilation-" + SOURCE + "-1", 1752620,
                   "994183b909adc77d5b9af88d47056d63d5565869549f56dfb321d223d6ade6fc"),
    "checkpoint": (16160842745, "erh-joint-build-checkpoint-" + SOURCE + "-1", 1642157766,
                   "e6ce955081c5d845c14d0daeafd9de7d8c83e895c463a197dce7c36bae8006e0"),
}
ROOTS = (".lake/build/", ".lake/packages/GRH/grh-compact/.lake/build/")
DIAGNOSTIC_FILES = {
    "status.json", "joint-request.json", "complete-lean-path-inventory.json",
    "build-object-inventory.json", "joint-build.log", "ERHIntegrationAll.lean",
    "lakefile.integration-diagnostic.toml", "materialize-0.log",
    "materialize-1.log", "materialize-2.log",
}
REGENERATED = ("joint-request.json", "complete-lean-path-inventory.json",
               "ERHIntegrationAll.lean", "lakefile.integration-diagnostic.toml")


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def safe_name(name):
    p = PurePosixPath(name)
    need(bool(name) and not p.is_absolute() and ".." not in p.parts
         and "\\" not in name and "\x00" not in name and p.as_posix() == name,
         "Unsafe or noncanonical ZIP/inventory path: " + repr(name))
    return name


def zip_members(archive):
    members = {}
    for entry in archive.infolist():
        name = safe_name(entry.filename.rstrip("/") if entry.is_dir() else entry.filename)
        kind = stat.S_IFMT(entry.external_attr >> 16)
        need(kind in ((0, stat.S_IFDIR) if entry.is_dir() else (0, stat.S_IFREG)),
             "Non-regular ZIP member: " + name)
        if entry.is_dir():
            continue
        need(name not in members, "Duplicate ZIP member: " + name)
        members[name] = entry
    return members


def checkpoint_mapping(archive, inventory):
    for p, row in inventory.items():
        safe_name(p)
        need(any(p.startswith(root) for root in ROOTS), "Foreign checkpoint path: " + p)
        need(isinstance(row["bytes"], int) and row["bytes"] >= 0
             and len(row["sha256"]) == 64, "Malformed inventory record: " + p)
    result = {}
    for name, entry in zip_members(archive).items():
        candidates = [p for p in (name, ".lake/" + name) if p in inventory]
        need(len(candidates) == 1, "Unknown/ambiguous archive member: " + name)
        p = candidates[0]
        need(p not in result, "Duplicate mapped checkpoint path: " + p)
        need(entry.file_size == inventory[p]["bytes"], "Checkpoint size mismatch: " + p)
        result[p] = entry
    need(set(result) == set(inventory), "Checkpoint membership differs from complete inventory")
    return result


def authenticate(metadata, files):
    artifacts = json.loads(metadata.read_text())["artifacts"]
    for label, (aid, name, size, expected) in ARTIFACTS.items():
        matches = [a for a in artifacts if a["id"] == aid]
        need(len(matches) == 1, "Missing/duplicate original artifact " + label)
        a = matches[0]
        need(a["name"] == name and a["size_in_bytes"] == size and not a["expired"]
             and a["digest"] == "sha256:" + expected
             and a["workflow_run"]["id"] == RUN
             and a["workflow_run"]["head_sha"] == SOURCE,
             "Original artifact metadata differs: " + label)
        need(files[label].stat().st_size == size and digest(files[label]) == expected,
             "Downloaded artifact bytes differ: " + label)


def restore(archive, mapping, inventory, repo):
    need(shutil.disk_usage(repo).free > sum(v["bytes"] for v in inventory.values()) + 3 * 1024**3,
         "Insufficient disk headroom to restore complete checkpoint")
    restored = 0
    for p, entry in sorted(mapping.items()):
        target = repo / p
        need(target.resolve().is_relative_to(repo) and not target.is_symlink(),
             "Checkpoint destination escapes checkout: " + p)
        if target.exists():
            need(target.is_file() and target.stat().st_size == inventory[p]["bytes"]
                 and digest(target) == inventory[p]["sha256"],
                 "Conflicting existing build file: " + p)
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            tmp = None
            try:
                with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as dst:
                    tmp = Path(dst.name)
                    h = hashlib.sha256()
                    with archive.open(entry) as src:
                        for data in iter(lambda: src.read(1024 * 1024), b""):
                            h.update(data)
                            dst.write(data)
                need(tmp.stat().st_size == inventory[p]["bytes"] and h.hexdigest() == inventory[p]["sha256"],
                     "Checkpoint object digest differs: " + p)
                os.chmod(tmp, 0o644)
                os.replace(tmp, target)
            finally:
                if tmp is not None:
                    tmp.unlink(missing_ok=True)
        restored += 1
    need(restored == len(inventory), "Incomplete checkpoint restoration")
    return restored


def self_test():
    import io
    data = b"object"
    p = ".lake/build/lib/lean/Fixture.olean"
    inv = {p: {"bytes": len(data), "sha256": sha(data)}}
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w") as z:
        z.writestr("build/lib/lean/Fixture.olean", data)
    with zipfile.ZipFile(stream) as z, tempfile.TemporaryDirectory() as tmp:
        mapping = checkpoint_mapping(z, inv)
        assert restore(z, mapping, inv, Path(tmp).resolve()) == 1
        assert digest(Path(tmp) / p) == inv[p]["sha256"]
    for bad in ("../escape", "/absolute", "build//bad", "build/../bad", "build\\bad"):
        try:
            safe_name(bad)
        except ValueError:
            pass
        else:
            raise AssertionError("Unsafe path accepted: " + bad)
    with zipfile.ZipFile(stream) as z:
        try:
            checkpoint_mapping(z, {})
        except ValueError:
            pass
        else:
            raise AssertionError("Unexpected member accepted")
    print("JOINT_CHECKPOINT_RESTORE_CONTROLS_PASSED")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--source", type=Path)
    parser.add_argument("--metadata", type=Path)
    parser.add_argument("--diagnostic", type=Path)
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--control-sha")
    parser.add_argument("--budget-seconds", type=int, default=18000)
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    need(all((args.source, args.metadata, args.diagnostic, args.checkpoint, args.out, args.control_sha)),
         "Missing resume inputs")
    repo = args.source.resolve()
    need(subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip() == SOURCE,
         "Checkpoint source revision differs")
    subprocess.run(["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--"], check=True)
    authenticate(args.metadata, {"diagnostic": args.diagnostic, "checkpoint": args.checkpoint})
    with zipfile.ZipFile(args.diagnostic) as diagnostics, zipfile.ZipFile(args.checkpoint) as checkpoint:
        need(set(zip_members(diagnostics)) == DIAGNOSTIC_FILES, "Diagnostic archive membership differs")
        old = json.loads(diagnostics.read("status.json"))
        inv = json.loads(diagnostics.read("build-object-inventory.json"))
        need(old["schema"] == "erh-complete-combined-source-compilation-v1"
             and old["commit"] == SOURCE and old["status"] == "joint_compilation_incomplete"
             and old["proofAcceptanceIssued"] is False and old["fullJointCompilationPassed"] is False
             and old["originalLakefileUnchanged"] is True
             and old["compilation"]["resourceStop"] == "bounded_runner_time_exhausted"
             and old["retainedBuildFiles"] == len(inv) == 25409
             and all(x["exitCode"] == 0 for x in old["materialization"]),
             "Original checkpoint status differs")
        need(sha(diagnostics.read("joint-build.log")) == old["compilation"]["logSha256"],
             "Original compiler log differs")
        need(subprocess.check_output(["lean", "--version"], cwd=repo, text=True).strip() == old["lean"],
             "Compiler identity differs from checkpoint")
        for name, pin in old["packagePins"].items():
            need(subprocess.check_output(["git", "-C", str(repo / ".lake/packages" / name),
                                          "rev-parse", "HEAD"], text=True).strip() == pin,
                 "Checkpoint package pin differs: " + name)
        mapping = checkpoint_mapping(checkpoint, inv)
        sys.path.insert(0, str(repo / "verification/formal-target-integration"))
        import compile_all as driver
        need(driver.REPO == repo, "Imported wrong compilation driver")
        original_prepare = driver.prepare
        receipt = {"schema": "erh-exact-joint-checkpoint-resume-v1",
                   "sourceCommit": SOURCE, "controlCommit": args.control_sha,
                   "originalRun": RUN,
                   "artifacts": {k: {"id": v[0], "sha256": v[3]} for k, v in ARTIFACTS.items()},
                   "proofAcceptanceIssued": False, "restoredFiles": 0,
                   "checkpointMemoryMiB": old["leanMemoryMiB"]}
        def prepare(out, measured_budget):
            receipt["measuredBudgetMiB"] = measured_budget
            snap = driver.controls.resource_snapshot(out)
            # Preserve the exact original compiler arguments and independently
            # require at least the original driver's minimum reserved headroom.
            need(snap["effectiveAvailableMiB"] >= old["leanMemoryMiB"] + driver.controls.MIN_RESERVE_MIB,
                 "Insufficient memory headroom for the original compiler arguments")
            owners, coverage = original_prepare(out, old["leanMemoryMiB"])
            for name in REGENERATED:
                need((out / name).read_bytes() == diagnostics.read(name),
                     "Regenerated exact source graph/configuration differs: " + name)
            receipt["exactGraphMatched"] = True
            receipt["restoredFiles"] = restore(checkpoint, mapping, inv, repo)
            need(driver.controls.resource_snapshot(out)["effectiveAvailableMiB"]
                 >= old["leanMemoryMiB"] + driver.controls.MIN_RESERVE_MIB,
                 "Insufficient memory headroom after restoration")
            save(out / "checkpoint-resume-receipt.json", receipt)
            print("JOINT_CHECKPOINT_RESTORED", receipt["restoredFiles"], flush=True)
            return owners, coverage
        driver.prepare = prepare
        sys.argv = [str(driver.__file__), "--out", str(args.out), "--budget-seconds", str(args.budget_seconds)]
        try:
            driver.main()
        finally:
            if args.out.is_dir():
                save(args.out / "checkpoint-resume-receipt.json", receipt)
                status = args.out / "status.json"
                if status.is_file() and receipt.get("exactGraphMatched"):
                    state = json.loads(status.read_text())
                    state["measuredLeanMemoryMiB"] = state.get("leanMemoryMiB")
                    state["leanMemoryMiB"] = old["leanMemoryMiB"]
                    state["checkpointSourceRun"] = RUN
                    state["controlCommit"] = args.control_sha
                    save(status, state)


if __name__ == "__main__":
    main()
