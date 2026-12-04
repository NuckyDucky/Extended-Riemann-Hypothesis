"""Recreate, compile, independently replay and seal one archived Dottie shard."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import file_digest
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


TOOLS = Path(__file__).resolve().parent
CORE = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
FOUNDATION = ["Classical.choice", "Quot.sound", "propext"]
ROW_SOURCE = re.compile(r"DottiePairedRow([1-9][0-9]*)\.lean\Z")


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def check_rows():
    rows = {}
    for line in (TOOLS / "stable-production-rows.sha256").read_text(encoding="ascii").splitlines():
        sha, name = line.split("  ", 1)
        match = ROW_SOURCE.fullmatch(name)
        if not match or not re.fullmatch(r"[a-f0-9]{64}", sha) or int(match[1]) in rows:
            raise ValueError("Invalid original row source table.")
        rows[int(match[1])] = sha
    if list(rows) != list(range(513, 16639)):
        raise ValueError("The production source table must cover every original row.")
    return rows


def selected_shard(packet, part):
    plan = json.loads((TOOLS / "stable-production-matrix.json").read_text(encoding="utf-8"))
    if (plan["lean"], plan["first"], plan["last"], plan["blockWidth"], plan["rowCount"]) != ("4.35.0", 513, 16638, 1024, 16126):
        raise ValueError("Unsupported Dottie production plan.")
    work = sorted(plan["include"], key=lambda entry: entry["first"])
    if (len(work) != 108 or work[0]["first"] != 513 or work[-1]["last"] != 16638
            or len({(entry["packet"], entry["part"]) for entry in work}) != len(work)
            or any(a["last"] + 1 != b["first"] or a["first"] > a["last"] for a, b in zip(work, work[1:]))):
        raise ValueError("The numbered shards must form an exact partition of the original rows.")
    entry = next(row for row in work if row["packet"] == packet and row["part"] == part)
    return plan, entry


def replay(support, scratch, evidence, packet, part, check_two=False):
    plan, entry = selected_shard(packet, part)
    expected = check_rows()
    first, last = entry["first"], entry["last"]
    if check_two:
        if first != 513:
            raise ValueError("The common-import canary must be drawn from the original first two signed rows.")
        last = 514
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=support, encoding="utf-8").strip()
    if CORE not in version or "Lean (version 4.35.0," not in version:
        raise ValueError("The shard must build under the pinned Lean 4.35.0 release.")
    library = support / ".lake/build/lib/lean"
    artifacts = support / ".lake/packages/mathlib"
    mathlib = subprocess.check_output(["git", "-C", artifacts, "rev-parse", "HEAD"], encoding="utf-8").strip()
    if mathlib != MATHLIB:
        raise ValueError("Unexpected Mathlib checkout for the Dottie shard.")
    support_audit = json.loads((support / "support-receipt.json").read_text(encoding="utf-8"))
    if (support_audit["compiler"] != version or support_audit["mathlib"] != mathlib
            or support_audit["inputsSha256"] != digest(TOOLS / "stable-packed-support.json")):
        raise ValueError("The shared witness objects came from a different build.")
    for relative, expected_hash in support_audit["objects"].items():
        path = (library / relative).resolve(strict=True)
        if not path.is_relative_to(library.resolve()) or digest(path) != expected_hash:
            raise ValueError(f"The shared Linux witness object changed: {relative}.")

    scratch.mkdir(parents=True, exist_ok=False)
    evidence.mkdir(parents=True, exist_ok=False)
    dest = evidence / "objects"
    dest.mkdir()
    start = time.monotonic()
    candidate = scratch / "candidates.csv"
    subprocess.run(["lake", "env", "lean", "-j1", "-M4500", "--tstack=65536", "-DwarningAsError=true", "--run",
                    support / "source/DottieScoreCandidates.lean", "paired", candidate, str(first), str(last + 1), "1024"],
                   cwd=support, check=True)
    blocks = sum(int(line.split(",", 3)[2]) for line in candidate.read_text(encoding="ascii").splitlines())
    if not check_two and blocks != entry["rowWork"]:
        raise ValueError("Candidate generation did not cover the original shard.")
    lean = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=support,
                                        encoding="utf-8").strip()) / "bin/lean"
    snapshot = scratch / "dottie.snap"
    common = scratch / "SharedImports.lean"
    common.write_text("import DottieWitnessPairBlocks\n", encoding="utf-8")
    save_header = subprocess.run(["lake", "env", lean, "-j1", "-M7000", "--tstack=65536",
                                  f"--incr-header-save={snapshot}", common], cwd=support,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
    (evidence / "shared-imports.log").write_text(save_header.stdout, encoding="utf-8")
    warm = save_header.returncode == 0
    if warm:
        if not snapshot.is_file():
            raise ValueError("Lean reported success without producing the shared import snapshot.")
    else:
        print(save_header.stdout, flush=True)
        memory_error = "excessive memory consumption detected at 'interpreter' (potential solution: increase memory consumption threshold)"
        if save_header.returncode != 1 or save_header.stdout.strip() != memory_error:
            save_header.check_returncode()
        print("The snapshot hit Lean's memory cap. Continue with one separately loaded row at a time.", flush=True)
    wrapper = TOOLS / "run-stable-dottie-row.sh"
    row_hashes = scratch / "rows.sha256"
    row_hashes.write_text("".join(f"{expected[index]}  DottiePairedRow{index}.lean\n"
                                  for index in range(first, last + 1)), encoding="ascii")
    build_logs = scratch / "attempts"
    build_logs.mkdir()
    env = dict(os.environ, STABLE_DOTTIE_LEAN=str(lean), STABLE_DOTTIE_HEADER=str(snapshot) if warm else "",
               STABLE_DOTTIE_ROWS=str(row_hashes), STABLE_DOTTIE_RUN_LOGS=str(build_logs),
               STABLE_DOTTIE_MEMORY_LIMIT="5000" if warm else "7000",
               STABLE_DOTTIE_RETRY_LIMIT="8000" if warm else "9500")
    env.pop("DOTTIE_CHECKPOINT_SPOOL", None)

    def compile_range(lo, hi, folder):
        try:
            subprocess.run(["lake", "env", "node", TOOLS / "replay-paired-rows.mjs", candidate, folder, wrapper,
                            str(lo), str(hi), "1024", "--witness"], cwd=support, env=env, check=True)
        except subprocess.CalledProcessError:
            logs = sorted(folder.glob("DottiePairedRow*.log"), key=lambda log: log.stat().st_mtime, reverse=True)
            if logs:
                lines = logs[0].read_text(encoding="utf-8", errors="replace").splitlines()
                for line in lines[-20:]:
                    print(line[:600], flush=True)
            raise

    middle = (first + last) // 2
    groups = [(first, middle, scratch / "lower")]
    if warm and middle < last:
        groups.append((middle + 1, last, scratch / "upper"))
    elif not warm:
        groups = [(first, last, scratch / "cold")]
    with ThreadPoolExecutor(max_workers=len(groups)) as pool:
        for task in [pool.submit(compile_range, *group) for group in groups]:
            task.result()

    checked = {}
    pending = []

    def check_pending():
        name = pending[0]
        listing = scratch / f"{name}.tsv"
        listing.write_text("".join(f"{name}\t{dest / (name + '.olean')}\n" for name in pending), encoding="utf-8")
        replay_env = dict(env, ERH_SHARED_REPLAY_MANIFEST=str(listing))
        command = ('export LEAN_PATH="$1:$LEAN_PATH"; shift; exec "$@"')
        log = evidence / f"{name}.replay.log"
        with log.open("wb") as stream:
            subprocess.run(["lake", "env", "bash", "-eu", "-c", command, "stable-replay", dest, lean, "-j1", "-M7000",
                            "--tstack=65536", TOOLS / "ReplayStablePackedRows.lean"], cwd=support, env=replay_env,
                           stdout=stream, stderr=subprocess.STDOUT, check=True)
        actual = [line.removeprefix("KERNEL_REPLAY ") for line in log.read_text(encoding="utf-8").splitlines()
                  if line.startswith("KERNEL_REPLAY ")]
        if actual != pending:
            raise ValueError("The kernel did not replay the exact archived shard rows in order.")
        for row in pending:
            checked[row]["replayLog"] = log.name
            checked[row]["replaySha256"] = digest(log)
        pending.clear()

    for lo, hi, folder in groups:
        for index in range(lo, hi + 1):
            name = f"DottiePairedRow{index}"
            source = folder / f"{name}.lean"
            if digest(source) != expected[index]:
                raise ValueError(f"The regenerated production source differs for row {index}.")
            build = folder / f"{name}.log"
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", build.read_text(encoding="utf-8"))
            if (len(reports) != 1 or reports[0][0] != f"QuarticModel.dottiePairedRow{index}"
                    or sorted(reports[0][1].split(", ")) != FOUNDATION):
                raise ValueError(f"Unexpected axiom report for row {index}.")
            objects = {}
            for suffix in (".olean", ".olean.private", ".olean.server"):
                obj = folder / (name + suffix)
                if obj.is_file():
                    shutil.copyfile(obj, dest / obj.name)
                    objects[obj.name] = digest(dest / obj.name)
            if f"{name}.olean" not in objects:
                raise ValueError(f"The original row {index} emitted no Lean proof object.")
            checked[name] = {"sourceSha256": expected[index], "objects": objects, "axioms": FOUNDATION}
            pending.append(name)
            if len(pending) == 8:
                check_pending()
    if pending:
        check_pending()
    (evidence / "receipt.json").write_text(json.dumps({"sourceCommit": os.environ.get("GITHUB_SHA"),
        "proofCommit": plan["productionProof"], "compiler": version, "mathlib": mathlib, "shard": entry,
        "sharedImportsCanary": check_two,
        "compileMode": "shared-imports" if warm else "cold",
        "supportReceiptSha256": digest(support / "support-receipt.json"), "rows": checked,
        "seconds": round(time.monotonic() - start, 2)}, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("support", type=Path)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("packet", type=int)
    parser.add_argument("part", type=int)
    parser.add_argument("--check-two", action="store_true", help="Check the original first two rows with the production importer.")
    options = parser.parse_args()
    replay(options.support.resolve(), options.scratch.resolve(), options.evidence.resolve(), options.packet, options.part,
           options.check_two)
