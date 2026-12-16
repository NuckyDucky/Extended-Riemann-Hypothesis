"""Public replay entry point. A normal run always requires fresh kernel acceptance."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import threading

from .toolchain import download

PACKAGE = Path(__file__).resolve().parent
ROOT = PACKAGE if (PACKAGE / "standalone/verify.py").is_file() else PACKAGE.parent
CHAIN = "leanprover/lean4:v4.35.0"


def run(args, env, cwd):
    print("Running", " ".join(map(str, args)), flush=True)
    # The kernel has no percentage API. Report elapsed time without inventing progress.
    started = time.monotonic()
    stop = threading.Event()
    def heartbeat():
        terminal = sys.stdout.isatty()
        while not stop.wait(1 / 30 if terminal else 60):
            elapsed = time.monotonic() - started
            if terminal:
                print(f"\rElapsed {elapsed:9.2f} s", end="", flush=True)
            else:
                print(f"Still running ({elapsed:.0f} s elapsed)", flush=True)
    timer = threading.Thread(target=heartbeat, daemon=True)
    timer.start()
    try:
        subprocess.run(args, env=env, cwd=cwd, check=True)
    finally:
        stop.set()
        timer.join()
        if sys.stdout.isatty():
            print()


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
    print("Replaying the exported declarations in an empty kernel...", flush=True)
    run([binary(env, "lean"), "--run", root / "standalone/Rebuild.lean", export, module], env, work)
    export.unlink()
    run([binary(env, "leanchecker"), "--fresh", "FiniteGridERH"], dict(env, LEAN_PATH=str(lib)), project)
    print("ERH_MODULE_RECHECK_PASS", module.stat().st_size, "bytes", flush=True)


def execute(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["lean", "rebuild", "audit", "wolfram"], nargs="?", default="lean",
                   help="default: fresh Lean replay. audit checks recorded results only")
    p.add_argument("--download", action="store_true", help="use a new temporary Lean distribution")
    p.add_argument("--out", type=Path, help="keep the rebuilt project in a new directory")
    p.add_argument("--bridge", action="store_true", help="also build and test LeanLink with rebuild")
    p.add_argument("--library", type=Path, help="reuse a compiled TypeTheory library (Windows)")
    p.add_argument("--source", action="store_true", help="build the pinned Wolfram paclets from source")
    p.add_argument("--entitlement", action="store_true", help="allow use of on-demand Wolfram credits")
    args = p.parse_args(argv)
    root = ROOT
    closure = root / "wolfram/Verification/closure"
    if args.bridge and args.mode != "rebuild":
        p.error("--bridge requires rebuild")
    if args.out and args.mode not in ("rebuild", "wolfram"):
        p.error("--out requires rebuild or wolfram")
    if args.out and args.out.exists():
        p.error("--out must be a new directory")
    if (args.source or args.library or args.entitlement) and args.mode != "wolfram":
        p.error("--source, --library and --entitlement require wolfram")
    if args.mode == "wolfram":
        if os.environ.get("WOLFRAMSCRIPT_ENTITLEMENTID") and not args.entitlement:
            p.error("An entitlement is configured. Omit it for local use or explicitly pass --entitlement.")
        if args.entitlement and not os.environ.get("WOLFRAMSCRIPT_ENTITLEMENTID"):
            p.error("Missing WOLFRAMSCRIPT_ENTITLEMENTID")
        if os.name != "nt" or not shutil.which("wolframscript"):
            p.error("Wolfram replay needs Windows x64 and wolframscript 15.0.0 on PATH")
        if args.source and args.library:
            p.error("--source builds a fresh library, omit --library")
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_PLUGIN_PATH"):
        env.pop(name, None)
    env.pop("WOLFRAMSCRIPT_ENTITLEMENTID", None)
    env.update(ELAN_TOOLCHAIN=CHAIN, LEAN_NUM_THREADS="1")
    if sys.platform.startswith("linux"):
        import resource
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        goal = min(64 * 1024**2, hard) if hard != resource.RLIM_INFINITY else 64 * 1024**2
        if soft != resource.RLIM_INFINITY and soft < goal:
            resource.setrlimit(resource.RLIMIT_STACK, (goal, hard))
    with tempfile.TemporaryDirectory(prefix="erh-") as tmp:
        work = Path(tmp).resolve()
        run([sys.executable, "-I", "-B", closure / "audit.py"], env, work)
        if args.mode == "audit":
            return
        if args.download or args.source or not (env.get("LEAN435_BIN") or shutil.which("lean")):
            directory = download(work)
            if args.mode == "wolfram":
                home = work / "elan"
                target = home / "toolchains/leanprover--lean4---v4.35.0"
                target.parent.mkdir(parents=True)
                directory.parent.rename(target)
                env["ELAN_HOME"] = str(home)
                directory = target / "bin"
            env["LEAN435_BIN"] = str(directory)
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
            project = args.out.resolve() if args.out and args.mode == "rebuild" else work / "project"
            rebuild(root, project, env, work)
            if args.bridge:
                from .native import bridge
                bridge(root, project, env, work, binary(env, "lean"), binary(env, "lake"))
            if args.mode == "wolfram":
                from .native import full
                full(root, project, env, work, binary(env, "lean"), binary(env, "lake"), args)


def main(argv=None):
    try:
        execute(argv)
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(f"ERH verification incomplete. {exc}")


def lean():
    main(["lean", *sys.argv[1:]])


def wolfram():
    main(["wolfram", *sys.argv[1:]])
