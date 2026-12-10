#!/usr/bin/env python3
"""Build fresh, pinned external source closures and check selected exports.

The replay is of the selected target module, not a claim that every
dependency has separately undergone independent replay in this run.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MANIFEST = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
REPLAY = ROOT / "verification/stable-prime-horn-all-ranks/ReplayOne.lean"
AUDITOR = ROOT / "verification/ordered-mass-cylinder/verify_axioms.py"

def checked(cmd, **kw):
    return subprocess.check_output([str(x) for x in cmd], text=True, **kw).strip()

def execute(cmd, log, env=None, reject_sorry=False):
    log.parent.mkdir(parents=True, exist_ok=True)
    print("COMMAND", " ".join(str(x) for x in cmd), flush=True)
    with log.open("w", encoding="utf-8") as f:
        p = subprocess.Popen([str(x) for x in cmd], env=env, cwd=ROOT,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, encoding="utf-8", errors="replace")
        for line in p.stdout:
            f.write(line)
            f.flush()
            print(line, end="", flush=True)
        rc = p.wait()
    if rc:
        raise RuntimeError(f"exit {rc}: {log.name}")
    if reject_sorry:
        s = log.read_text(encoding="utf-8")
        if "sorryAx" in s or re.search(r"declaration uses ['\u2018]sorry", s):
            raise RuntimeError(f"incomplete proof: {log.name}")

def sha256(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def module_path(root, module):
    return root.joinpath(*module.split(".")).with_suffix(".lean")

def module_object(root, module):
    return root.joinpath(*module.split(".")).with_suffix(".olean")

def strip_block_comments(s):
    # Lean block comments are nested. Preserve newlines for import parsing.
    out = []
    i = depth = 0
    while i < len(s):
        pair = s[i:i+2]
        if pair == "/-":
            depth += 1
            out.extend("  ")
            i += 2
        elif depth and pair == "-/":
            depth -= 1
            out.extend("  ")
            i += 2
        else:
            out.append(s[i] if not depth or s[i] == "\n" else " ")
            i += 1
    return "".join(out)

def imports(path):
    s = strip_block_comments(path.read_text(encoding="utf-8"))
    names = []
    for line in s.splitlines():
        line = line.split("--", 1)[0]
        m = re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+?)\s*$", line)
        if m:
            names.extend(m.group(1).split())
    return names

def dependency_order(root, target):
    order, done, active = [], set(), set()
    def visit(mod):
        if mod in done:
            return
        if mod in active:
            raise RuntimeError(f"source import cycle: {mod}")
        p = module_path(root, mod)
        if not p.is_file():
            raise RuntimeError(f"missing source: {mod}")
        active.add(mod)
        for dep in imports(p):
            if module_path(root, dep).is_file():
                visit(dep)
            elif dep.startswith(("Lib.", "New.")):
                raise RuntimeError(f"unresolved upstream import {dep} in {mod}")
        active.remove(mod)
        done.add(mod)
        order.append(mod)
    visit(target)
    return order

def check_base():
    version = checked(["lean", "--version"])
    if "version 4.35.0," not in version or "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
        raise RuntimeError(f"wrong compiler: {version}")
    if (ROOT / "lean-toolchain").read_text().strip() != MANIFEST["lean"]:
        raise RuntimeError("wrong toolchain file")
    if checked(["git", "-C", ROOT / ".lake/packages/mathlib", "rev-parse", "HEAD"]) != MANIFEST["mathlib"]:
        raise RuntimeError("wrong Mathlib commit")
    return version

def replay(module, obj, out, env, mem):
    e = env.copy()
    e["ERH_BATCH_MODULE"] = module
    e["ERH_BATCH_OLEAN"] = str(obj)
    log = out / "logs" / "target.replay.log"
    print("REPLAY_START", module, flush=True)
    execute(["lean", "-j1", f"-M{mem}", "--tstack=400000", REPLAY], log, e, True)
    if log.read_text().strip() != "KERNEL_REPLAY " + module:
        raise RuntimeError("invalid independent replay receipt")
    print("REPLAY_PASS", module, flush=True)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=("upstream", "seed"))
    ap.add_argument("target")
    ap.add_argument("--upstream", type=Path)
    ap.add_argument("--out", required=True, type=Path)
    ap.add_argument("--memory", type=int, default=10000)
    a = ap.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    (out / "logs").mkdir(exist_ok=True)
    version = check_base()
    (out / "compiler.txt").write_text(version + "\n", encoding="utf-8")
    shutil.copy2(ROOT / "lean-toolchain", out)
    shutil.copy2(ROOT / "lake-manifest.json", out)
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    objroot = out / "objects"
    objroot.mkdir(exist_ok=True)
    env["LEAN_PATH"] = str(objroot) + os.pathsep + env.get("LEAN_PATH", "")
    if a.mode == "upstream":
        t = next(t for t in MANIFEST["targets"] if t["id"] == a.target)
        checkout = a.upstream.resolve()
        if checked(["git", "-C", checkout, "rev-parse", "HEAD"]) != MANIFEST["upstream"]["commit"]:
            raise RuntimeError("upstream commit mismatch")
        if checked(["git", "-C", checkout, "status", "--porcelain", "--untracked-files=no"]):
            raise RuntimeError("upstream source checkout modified")
        srcroot = checkout / MANIFEST["upstream"]["source"]
        if (srcroot.parent / "lean-toolchain").read_text().strip() != MANIFEST["lean"]:
            raise RuntimeError("upstream toolchain mismatch")
        upstream_manifest = json.loads((srcroot.parent / "lake-manifest.json").read_text())
        if not any(p.get("name") == "mathlib" and p.get("rev") == MANIFEST["mathlib"] for p in upstream_manifest["packages"]):
            raise RuntimeError("upstream Mathlib pin mismatch")
        module = t["module"]
        if checked(["git", "hash-object", module_path(srcroot, module)]) != t["gitBlob"]:
            raise RuntimeError("target Git blob mismatch")
        order = dependency_order(srcroot, module)
        flags = ["--tstack=400000", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                 "-DmaxSynthPendingDepth=3", "-Dpp.unicode.fun=true", "-DmaxHeartbeats=4000000",
                 "-DwarningAsError=false"]
        exports = t["exports"]
        shutil.copy2(srcroot.parent / "LICENSE", out / "UPSTREAM-LICENSE")
    else:
        if a.target not in MANIFEST["seeds"]:
            raise RuntimeError("unknown seed")
        module = a.target
        srcroot = HERE / "lean"
        order = [module]
        flags = ["--tstack=400000", "-DautoImplicit=false", "-DwarningAsError=true"]
        exports = re.findall(r"^#print axioms (\S+)", module_path(srcroot, module).read_text(encoding="utf-8"), re.M)
        if not exports:
            raise RuntimeError("no seed exports")
    source_records = [{"module": m, "sourceSha256": sha256(module_path(srcroot, m)),
                       "imports": imports(module_path(srcroot, m))} for m in order]
    (out / "source-closure.json").write_text(json.dumps(source_records, indent=2)+"\n")
    (out / "target.json").write_text(json.dumps({"mode":a.mode,"id":a.target,"module":module,
        "exports":exports,"upstream":MANIFEST["upstream"] if a.mode=="upstream" else None,
        "head":checked(["git","rev-parse","HEAD"]), "mathlib":MANIFEST["mathlib"],
        "memoryMiB":a.memory}, indent=2)+"\n")
    print("SOURCE_CLOSURE", module, len(order), flush=True)
    for m in order:
        src = module_path(srcroot, m)
        obj = module_object(objroot, m)
        obj.parent.mkdir(parents=True, exist_ok=True)
        print("BUILD_START", m, flush=True)
        execute(["lean", "-j1", f"-M{a.memory}", *flags, f"--root={srcroot}", "-o", obj, src],
                out / "logs" / (m + ".build.log"), env, True)
        if not obj.is_file():
            raise RuntimeError(f"missing compiled object {m}")
        print("BUILD_PASS", m, flush=True)
    obj = module_object(objroot,module)
    shutil.copy2(module_path(srcroot,module),out/"target.lean")
    audit = out / "Audit.lean"
    audit.write_text("import " + module + "\n\n" + "\n".join(
        "#check @" + n + "\n#print axioms " + n for n in exports)+"\n", encoding="utf-8")
    audit_log = out / "logs" / "audit.log"
    execute(["lean", "-j1", f"-M{a.memory}", "--tstack=400000", "-DwarningAsError=true", audit],
            audit_log, env, True)
    execute([sys.executable,AUDITOR,audit,audit_log],out/"logs"/"axioms.log",env)
    replay(module,obj,out,env,a.memory)
    (out/"PASS").write_text(f"{a.mode} {a.target} {module}\n",encoding="utf-8")
    files = sorted(p for p in out.rglob("*") if p.is_file() and p.name != "SHA256SUMS")
    (out/"SHA256SUMS").write_text("".join(f"{sha256(p)}  {p.relative_to(out).as_posix()}\n" for p in files))
    print("EXTERNAL_TARGET_PASS", a.target, module, flush=True)

if __name__ == "__main__":
    main()
