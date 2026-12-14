#!/usr/bin/env python3
"""Compile and replay the Liu Mellin comparison with the pinned toolchain.

This checks the new module against compiled Mathlib imports. It does not
claim a new empty-kernel replay of Mathlib or of the all-field ERH theorem.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULE = "LiuMellinKernel"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def capture(command: list[str], env: dict[str, str] | None = None) -> str:
    return subprocess.check_output(command, cwd=HERE, env=env, text=True).strip()


def run(command: list[str], log: Path, env: dict[str, str]) -> str:
    with log.open("w", encoding="utf-8") as handle:
        result = subprocess.run(command, cwd=HERE, env=env, stdout=handle,
                                stderr=subprocess.STDOUT, text=True)
    output = log.read_text(encoding="utf-8")
    print(output, end="" if output.endswith("\n") else "\n", flush=True)
    if result.returncode:
        raise RuntimeError(f"command failed ({result.returncode}); see {log}")
    if "sorryAx" in output or "declaration uses 'sorry'" in output:
        raise RuntimeError(f"incomplete proof in {log.name}")
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    out = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix="liu-mellin-"))
    out.mkdir(parents=True, exist_ok=True)
    objects = out / "objects"
    objects.mkdir(exist_ok=True)

    version = capture(["lake", "env", "lean", "--version"])
    if "version 4.35.0," not in version or LEAN_COMMIT not in version:
        raise RuntimeError(f"unexpected Lean compiler: {version}")
    mathlib = capture(["git", "-C", str(HERE / ".lake/packages/mathlib"),
                       "rev-parse", "HEAD"])
    if mathlib != MATHLIB:
        raise RuntimeError(f"unexpected Mathlib revision: {mathlib}")
    if (HERE / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.35.0":
        raise RuntimeError("unexpected toolchain pin")

    keys = ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"]
    expression = "import os,json;print(json.dumps({k:os.environ.get(k,'') for k in " + repr(keys) + "}))"
    lean_environment = json.loads(capture(["lake", "env", sys.executable, "-c", expression]))
    env = os.environ.copy()
    env.update(lean_environment)
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = str(objects) + os.pathsep + env.get("LEAN_PATH", "")
    prefix = capture(["lake", "env", "lean", "--print-prefix"])
    lean = str(Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean"))
    source = HERE / f"{MODULE}.lean"
    body = source.read_text(encoding="utf-8")
    roots = re.findall(r"^#print axioms (\S+)", body, re.M)
    if not roots or len(roots) != len(set(roots)):
        raise RuntimeError("expected a nonempty, unique theorem audit list")
    obj = objects / f"{MODULE}.olean"
    common = [lean, "-j1", "-M6000", "--tstack=400000", "-DwarningAsError=true"]
    print(f"COMPILER {version}\nMATHLIB {mathlib}\nBUILD {MODULE}", flush=True)
    output = run(common + ["--root=.", "-o", str(obj), source.name], out / "build.log", env)
    if not obj.is_file():
        raise RuntimeError("compiler did not produce the requested object")
    axioms = set()
    for name in roots:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", output)
        if match:
            used = {x.strip() for x in match.group(1).split(",") if x.strip()}
            if not used <= ALLOWED:
                raise RuntimeError(f"unapproved axioms for {name}: {sorted(used - ALLOWED)}")
            axioms.update(used)
        elif f"'{name}' does not depend on any axioms" not in output:
            raise RuntimeError(f"missing axiom report for {name}")
    print(f"AXIOM_ALLOWLIST_PASS {len(roots)}", flush=True)

    env["ERH_BATCH_MODULE"] = MODULE
    env["ERH_BATCH_OLEAN"] = str(obj)
    replay = ROOT / "verification/stable-prime-horn-all-ranks/ReplayOne.lean"
    output = run(common + [str(replay)], out / "replay.log", env)
    if output.strip() != f"KERNEL_REPLAY {MODULE}":
        raise RuntimeError("unexpected independent module replay result")
    record = {
        "status": "pass", "module": MODULE, "lean": version,
        "mathlib": mathlib, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "source": source.relative_to(ROOT).as_posix(), "theorems": roots,
        "axioms": sorted(axioms), "warning_as_error": True,
        "replay": "LeanChecker.replayFromImports of the new module against compiled imports",
        "scope": "Liu section 21.5 multiplier and local analytic comparison; not the entire paper",
    }
    (out / "result.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(f"LIU_MELLIN_COMPARISON_PASS {len(roots)}\nEVIDENCE {out}", flush=True)


if __name__ == "__main__":
    main()
