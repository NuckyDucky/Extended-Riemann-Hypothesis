"""Public replay entry point. A normal run always requires fresh kernel acceptance."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from .toolchain import download

PACKAGE = Path(__file__).resolve().parent
ROOT = PACKAGE if (PACKAGE / "standalone/verify.py").is_file() else PACKAGE.parent
CHAIN = "leanprover/lean4:v4.35.0"


def run(args, env, cwd):
    print("Running", " ".join(map(str, args)), flush=True)
    subprocess.run(args, env=env, cwd=cwd, check=True)


def binary(env, name):
    path = shutil.which(name, path=env["PATH"])
    if not path:
        raise ValueError(f"Missing {name}. Try --download.")
    return path


def rebuild(root, project, env, work):
    lib = project / ".lake/build/lib/lean"
    project.mkdir(parents=True, exist_ok=False)
    lib.mkdir(parents=True)
    (project / "lean-toolchain").write_text(CHAIN + "\n", encoding="ascii")
    (project / "lakefile.toml").write_text('name = "ERHReplay"\n', encoding="ascii")
    export = work / "proof.ndjson"
    run([sys.executable, "-I", "-B", root / "standalone/verify.py", "--inspect-only",
         "--extract", export], env, work)
    module = lib / "FiniteGridERH.olean"
    run([binary(env, "lean"), "--run", root / "standalone/Rebuild.lean", export, module], env, work)
    export.unlink()
    run([binary(env, "leanchecker"), "--fresh", "FiniteGridERH"], dict(env, LEAN_PATH=str(lib)), project)
    print("ERH_MODULE_RECHECK_PASS", module.stat().st_size, "bytes", flush=True)


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["lean", "rebuild", "audit"], nargs="?", default="lean")
    p.add_argument("--download", action="store_true", help="use a new temporary Lean distribution")
    p.add_argument("--out", type=Path, help="keep the rebuilt project in a new directory")
    p.add_argument("--bridge", action="store_true", help="also build and test LeanLink with rebuild")
    args = p.parse_args(argv)
    root = ROOT
    closure = root / "wolfram/Verification/closure"
    if (args.out or args.bridge) and args.mode != "rebuild":
        p.error("--out and --bridge require rebuild")
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_PLUGIN_PATH"):
        env.pop(name, None)
    env.update(ELAN_TOOLCHAIN=CHAIN, LEAN_NUM_THREADS="1")
    with tempfile.TemporaryDirectory(prefix="erh-") as tmp:
        work = Path(tmp).resolve()
        run([sys.executable, "-I", "-B", closure / "audit.py"], env, work)
        if args.mode == "audit":
            return
        if args.download or not (env.get("LEAN435_BIN") or shutil.which("lean")):
            env["LEAN435_BIN"] = str(download(work))
        if env.get("LEAN435_BIN"):
            directory = Path(env["LEAN435_BIN"]).resolve()
            env["LEAN435_BIN"] = str(directory)
            env["PATH"] = str(directory) + os.pathsep + env["PATH"]
        if args.mode == "lean":
            run([sys.executable, "-I", "-B", root / "standalone/verify.py"], env, work)
        else:
            version = subprocess.check_output([binary(env, "lean"), "--version"], env=env, cwd=work, text=True)
            if "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
                raise ValueError("Need official Lean 4.35.0. Retry with --download.")
            project = args.out.resolve() if args.out else work / "project"
            rebuild(root, project, env, work)
            if args.bridge:
                from .native import bridge
                bridge(root, project, env, work, binary(env, "lean"), binary(env, "lake"))
