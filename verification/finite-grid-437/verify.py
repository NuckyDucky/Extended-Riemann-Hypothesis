"""Rebuild the finite grid theorem on the pinned Lean 4.37.0 compiler.

Only the historical proof archive and a stock toolchain are required.
The optional --out directory must be new. See README.md for the library boundary.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parents[1] / "standalone"
TOOLCHAIN = "leanprover/lean4:v4.37.0"
COMMIT = "8ace68f13a4e75a6379035dc8cb6366221ca8c1d"
ROOT = "FieldTarget.FiniteGrid.supplied_erh"
STATEMENT = "ExtendedRiemannHypothesis.Statement"
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


def require(test, detail):
    if not test:
        raise ValueError(detail)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        while block := stream.read(1 << 20):
            h.update(block)
    return h.hexdigest()


def historical():
    spec = importlib.util.spec_from_file_location("original_verifier", ARCHIVE / "verify.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    require(module.ROOT == ROOT and module.TYPE == STATEMENT, "Review changed theorem")
    require(module.SHA == "50c6ed126bb79b0f0f05eaf67e7b7f27493b4152a3eeaac06b148d723c702e17",
            "Review changed archive digest")
    require(set(module.AXIOMS) == AXIOMS, "Review changed axiom list")
    return module


def toolchain(work):
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_PLUGIN_PATH"):
        env.pop(key, None)
    env.update(ELAN_TOOLCHAIN=TOOLCHAIN, LEAN_NUM_THREADS="1")
    if env.get("LEAN437_BIN"):
        bindir = Path(env["LEAN437_BIN"]).resolve()
    else:
        prefix = subprocess.check_output(
            ["lean", "--print-prefix"], cwd=work, env=env, text=True).strip()
        bindir = Path(prefix) / "bin"
    suffix = ".exe" if os.name == "nt" else ""
    exe = {t: bindir / (t + suffix) for t in ("lean", "leanchecker", "leanexport")}
    version = subprocess.check_output(
        [exe["lean"], "--version"], cwd=work, env=env, text=True).strip()
    print(version, flush=True)
    require("version 4.37.0," in version and COMMIT in version, "Use stock Lean 4.37.0")
    return exe, env


def capture(command, work, env, marker):
    result = subprocess.run(command, cwd=work, env=env, text=True,
                            encoding="utf-8", stdout=subprocess.PIPE)
    print(result.stdout, flush=True, end="")
    result.check_returncode()
    require(marker in result.stdout.splitlines(), "Missing confirmation " + marker)
    return result.stdout


def replay(exe, source, work, env):
    work.mkdir()
    capture([exe["leanchecker"], "--from-export", source], work, env,
            "Lean default kernel accepts the solution")


def rebuild(work, check_only):
    orig = historical()
    exe, clean = toolchain(work)
    source = work / "original.ndjson"
    print("Checking all 19 original proof parts", flush=True)
    with source.open("xb") as stream:
        orig.unpack(stream)
    orig.audit(source, None)
    if check_only:
        replay(exe, source, work / "empty", clean)
        print("LEAN_437_ARCHIVE_PASS", ROOT, flush=True)
        return

    lib = work / "lib"
    lib.mkdir()
    base = lib / "FiniteGridBase.olean"
    capture([exe["lean"], "-j1", "--tstack=65536", "--run",
             HERE / "RebuildBase.lean", source, base], lib, clean,
            "REBUILT_ERH_BASE 166474 constants, zero imports")
    local = dict(clean, LEAN_PATH=str(lib))
    name = "FiniteGridERH"
    shutil.copyfile(HERE / (name + ".lean"), lib / (name + ".lean"))
    print("Elaborating supplied_erh from conclusion and supplied_line", flush=True)
    subprocess.run([exe["lean"], "-j1", "--tstack=65536", "-o", name + ".olean",
                    name + ".lean"], cwd=lib, env=local, check=True)
    output = work / "finite-grid-437.ndjson"
    with output.open("xb") as stream:
        subprocess.run([exe["leanexport"], name, "--", ROOT],
                       cwd=lib, env=local, stdout=stream, check=True)
    with output.open("rb") as stream:
        meta = json.loads(stream.readline())["meta"]
    require(meta["lean"] == {"version": "4.37.0", "githash": COMMIT},
            "Unexpected export toolchain")
    report = {"original": orig.SHA, "compiler": COMMIT, "theorem": ROOT,
              "statement": STATEMENT, "bytes": output.stat().st_size,
              "sha256": digest(output)}
    print(json.dumps(report, indent=2), flush=True)
    replay(exe, output, work / "empty", clean)
    (work / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("LEAN_437_FINITE_GRID_PASS", ROOT, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="Keep files in a new directory")
    parser.add_argument("--archive-only", action="store_true",
                        help="Check the original terms directly using the 4.37 kernel")
    args = parser.parse_args()
    if args.out:
        work = args.out.resolve()
        work.mkdir(parents=True)
        rebuild(work, args.archive_only)
    else:
        with tempfile.TemporaryDirectory(prefix="erh437-") as tmp:
            rebuild(Path(tmp), args.archive_only)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        sys.exit(f"Verification failed. {exc}")
