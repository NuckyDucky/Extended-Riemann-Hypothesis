"""Windows launcher for the archived Wolfram checker. No saved proof environment required."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit import ARCHIVE, HERE, audit, read, require, sha, validate

DLL = "TypeTheoryKernel-Wolfram-15.0.dll"
GRAMMAR = "OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.olean"


def inputs(args, manifest):
    project = args.project.resolve() if args.project else None
    library = args.library.resolve()
    meta = read(library / "TypeTheoryKernel-Wolfram-15.0.0.json")
    require(meta["SystemID"] == "Windows-x86-64" and meta["WolframVersion"] == "15.0.0"
            and meta["Library"] == DLL and meta["Hash"] == manifest["program"], "checker manifest")
    paths = [library / DLL]
    if args.mode != "demo":
        require(project is not None, "--project is required for preflight and full")
        tc = (project / "lean-toolchain").read_text(encoding="utf-8-sig").strip()
        require(tc == "leanprover/lean4:v4.35.0", "expected Lean 4.35.0")
        lib = project / ".lake/build/lib/lean"
        paths.append(lib / "FiniteGridERH.olean")
        if getattr(args, "single_module", False):
            require(args.rebuilt and args.mode == "full", "single module requires rebuilt full mode")
            require(list(lib.rglob("*.olean")) == [paths[-1]], "expected a single proof module")
        else:
            paths.append(lib / GRAMMAR)
    hashes = {path.name: sha(path) for path in paths}
    for name, digest in hashes.items():
        if manifest["external"][name] != digest:
            require(args.rebuilt, "different input bytes: " + name)
            print("REBUILT", name, digest, flush=True)
    return project, library, hashes


def available():
    # MEMORYSTATUSEX has two DWORDs followed by seven DWORDLONGs.
    data = (ctypes.c_uint64 * 8)()
    data[0] = ctypes.sizeof(data)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(data)):
        raise ctypes.WinError()
    return data[2] / 2**30


def run(args):
    m = audit()
    project, lib, hashes = inputs(args, m)
    if args.mode == "preflight":
        print("PASS  Input files and checker manifest. Import and proof not yet tested.")
        return
    require(os.name == "nt" and shutil.which("wolframscript"), "Windows and wolframscript required")
    require(args.out is not None, "specify a new --out directory")
    demo = args.mode == "demo"
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    plan = dict(demo=demo, library=str(lib), project=str(project or out), output=str(out),
                session=str(out), archive=str(ARCHIVE), width=3 if demo else m["width"],
                identity=m["identity"], orderKey=m["orderKey"], replay=True, inputs=hashes,
                directSourceSHA256=sha(HERE / "Release.wls"))
    request = out / "plan.json"
    request.write_text(json.dumps(plan, indent=2), encoding="utf-8")
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0", LEAN_NUM_THREADS="1")
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_PLUGIN_PATH"):
        env.pop(name, None)
    def guard():
        require(available() >= 3, "RAM reserve")
        require(shutil.disk_usage(out).free >= 8 * 2**30, "disk reserve")
    guard()
    start = time.monotonic()
    receipt = out / "result.json"
    with (out / "console.log").open("xb") as log:
        driver = HERE / "Release.wls"
        if getattr(args, "single_module", False):
            env["ERH_DRIVER"] = str(driver)
            driver = HERE / "Bootstrap.wls"
        proc = subprocess.Popen(["wolframscript", "-local", "-file", str(driver), str(request)],
                                cwd=project or out, env=env, stdin=subprocess.DEVNULL, stdout=log,
                                stderr=subprocess.STDOUT, creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS |
                                subprocess.CREATE_NO_WINDOW)
        previous = None
        trimmed = 0
        try:
            while proc.poll() is None:
                guard()
                elapsed = time.monotonic() - start
                require(elapsed < args.minutes * 60, "time limit")
                if receipt.exists():
                    try:
                        r = read(receipt)
                    except (PermissionError, FileNotFoundError, json.JSONDecodeError):
                        time.sleep(.1)
                        continue
                    state = (r["status"], r.get("group", 0), r.get("done", 0), r.get("holding", False))
                    if state != previous:
                        print(round(elapsed), *state, flush=True)
                        previous = state
                    # Same optional Windows working-set trim used by the original supervisor.
                    if not demo and not args.no_trim and r["status"] in (
                            "CHECKING", "TRANSLATING_BATCH", "CHECKING_BATCH"):
                        if not trimmed or (elapsed - trimmed >= 120 and available() < (7 if state[1] >= 32 else 5)):
                            from headroom import trim_child
                            try:
                                print("Working set trim:", trim_child(proc, r["pid"]), flush=True)
                            except (OSError, subprocess.SubprocessError):
                                print("Working set trim unavailable", flush=True)
                            trimmed = elapsed
                time.sleep(1)
        finally:
            if proc.poll() is None:
                subprocess.run(["taskkill", "/PID", str(proc.pid), "/T", "/F"], check=True, timeout=15)
                proc.wait(timeout=15)
    require(proc.returncode == 0, f"worker exit {proc.returncode}, inspect {out}")
    validate(read(receipt), m, demo)
    print("PASS  Fresh Wolfram", args.mode, receipt)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["preflight", "demo", "full"])
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--project", type=Path)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--minutes", type=int, default=160)
    parser.add_argument("--single-module", action="store_true", help="use a fresh zero-import module")
    parser.add_argument("--no-trim", action="store_true")
    parser.add_argument("--rebuilt", action="store_true", help="allow locally rebuilt binary hashes")
    run(parser.parse_args())
