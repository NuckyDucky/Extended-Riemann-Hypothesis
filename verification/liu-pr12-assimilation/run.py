#!/usr/bin/env python3
"""Pinned source harvest and scoped probes. No provider admission or cross-toolchain objects."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
PLAN = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
STANDARD = set(PLAN["permittedAxioms"])

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def output(repo, *args):
    return subprocess.check_output(args, cwd=repo, text=True).strip()

def run(repo, log, args, env=None):
    with log.open("wb") as f:
        rc = subprocess.run(args, cwd=repo, stdout=f, stderr=subprocess.STDOUT, env=env).returncode
    print(log.read_text(encoding="utf-8", errors="replace")[-16000:], flush=True)
    if rc:
        raise RuntimeError(f"Exit {rc}: {args}; see {log}")

def save(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

def snapshots():
    for rec in PLAN["snapshots"]:
        raw = (HERE / "upstream" / rec["path"]).read_bytes()
        if blob(raw) != rec["gitBlob"] or len(raw) != rec["bytes"]:
            raise RuntimeError("Snapshot changed: " + rec["path"])

def imports(raw):
    # Lexical header inventory only. Lean remains the authoritative resolver.
    text = raw.decode("utf-8-sig")
    out, i, depth = [], 0, 0
    while i < len(text):
        pair = text[i:i+2]
        if pair == "/-":
            depth += 1; i += 2; out.append("  ")
        elif depth and pair == "-/":
            depth -= 1; i += 2; out.append("  ")
        elif depth:
            out.append("\n" if text[i] == "\n" else " "); i += 1
        elif pair == "--":
            j = text.find("\n", i)
            if j < 0:
                break
            i = j
        else:
            out.append(text[i]); i += 1
    if depth:
        raise RuntimeError("Unterminated comment in source inventory")
    names = []
    for line in "".join(out).splitlines():
        line = line.strip()
        if not line or line in ("module", "prelude"):
            continue
        m = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+(.+)", line)
        if not m:
            break
        names.extend(m.group(1).split())
    return names

def pinned(repo):
    if output(repo, "git", "rev-parse", "HEAD") != PLAN["upstream"]["commit"]:
        raise RuntimeError("Unexpected upstream revision")
    for rec in PLAN["snapshots"]:
        if blob((repo / rec["path"]).read_bytes()) != rec["gitBlob"]:
            raise RuntimeError("Upstream checkout differs: " + rec["path"])

def harvest(repo, out):
    pinned(repo)
    records = subprocess.check_output(["git", "-C", str(repo), "ls-tree", "-r", "-z", "HEAD"])
    tree = {}
    for row in records.split(b"\0"):
        if not row:
            continue
        meta, path = row.split(b"\t", 1)
        mode, typ, oid = meta.decode().split()
        if typ == "blob" and mode in ("100644", "100755"):
            tree[path.decode()] = oid
    modules = {p[4:-5].replace("/", "."): p for p in tree if p.startswith("src/") and p.endswith(".lean")}
    roots = [v["root"] for v in PLAN["upstreamProbes"].values()] + PLAN["additionalClosureRoots"]
    graph, files, external, missing = {}, {}, set(), set()
    todo = list(dict.fromkeys(roots))
    while todo:
        m = todo.pop()
        if m in graph:
            continue
        if m not in modules:
            if m.startswith(("New.", "Lib.")) or m in ("Statements", "Main", "New", "Lib"):
                missing.add(m)
            else:
                external.add(m)
            continue
        path = modules[m]
        raw = (repo / path).read_bytes()
        if blob(raw) != tree[path]:
            raise RuntimeError("Upstream Git blob mismatch: " + path)
        names = imports(raw)
        graph[m] = names
        files[path] = {"gitBlob": tree[path], "sha256": hashlib.sha256(raw).hexdigest(),
                       "bytes": len(raw), "imports": names}
        todo.extend(names)
        dest = out / "source" / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
    for rec in PLAN["snapshots"]:
        dest = out / "source" / rec["path"]
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes((repo / rec["path"]).read_bytes())
    save(out / "closure.json", {"accepted": False, "scope": "lexical source closure, no replay",
        "pin": PLAN["upstream"], "roots": roots, "modules": len(graph), "files": files,
        "externalImports": sorted(external), "missingLocalImports": sorted(missing)})
    if missing:
        raise RuntimeError("Missing local imports: " + repr(sorted(missing)))
    print("LIU_SOURCE_CLOSURE_CAPTURED", len(graph))

def audit(log, names):
    body = log.read_text(encoding="utf-8", errors="replace")
    reports = re.findall(r"(?m)^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", body)
    actual = {n: sorted(s.strip().strip("«»") for s in a.split(",") if s.strip()) for n, a in reports}
    if len(reports) != len(names) or set(actual) != set(names):
        raise RuntimeError("Named axiom reports incomplete: " + repr(actual))
    if any(set(a) - STANDARD for a in actual.values()) or re.search(r"sorryAx|declaration uses .sorry.", body, re.I):
        raise RuntimeError("Unexpected axioms: " + repr(actual))
    return actual

def native(repo, out, key):
    spec = PLAN["nativeProbes"][key]
    version = output(repo, "lean", "--version")
    if "version 4.35.0," not in version or PLAN["native"]["leanCommit"] not in version:
        raise RuntimeError("Wrong native compiler: " + version)
    raw = (HERE / "upstream" / spec["path"]).read_bytes()
    mods = imports(raw)
    if not mods or any(m != "Mathlib" and not m.startswith("Mathlib.") for m in mods):
        raise RuntimeError("Native pilot is not Mathlib-only")
    if key == "statements":
        mods = ["Mathlib"]
    run(repo, out / "cache.log", ["lake", "exe", "cache", "get", *sorted(set(mods))])
    if output(repo / ".lake/packages/mathlib", "git", "rev-parse", "HEAD") != PLAN["native"]["mathlib"]:
        raise RuntimeError("Wrong native mathlib")
    if key == "statements":
        run(repo, out / "field-target.log", ["lake", "build", "FieldTarget"])
    source = out / (spec["module"] + ".lean")
    source.write_bytes(raw)
    run(repo, out / "compile.log", ["lake", "env", "lean", "-j1", "-M6000",
        "--root=" + str(out), "-o", str(source.with_suffix(".olean")), str(source)])
    if re.search(r"sorryAx|declaration uses .sorry.", (out / "compile.log").read_text(errors="replace"), re.I):
        raise RuntimeError("Sorry in candidate compile")
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=str(out) + os.pathsep + output(repo, "lake", "env", "printenv", "LEAN_PATH"))
    caller = out / "Audit.lean"
    caller.write_text("import " + spec["module"] + "\n" +
                      "".join("#print axioms " + n + "\n" for n in spec["names"]), encoding="utf-8")
    run(repo, out / "audit.log", ["lean", "-j1", "-M6000", str(caller)], env)
    actual = audit(out / "audit.log", spec["names"])
    if key == "statements":
        caller = HERE / "StatementBridge.lean"
        run(repo, out / "bridge.log", ["lean", "-j1", "-M6000", str(caller)], env)
        actual.update(audit(out / "bridge.log", ["ERH.LiuPR12.native_strip_of_liu",
            "ERH.LiuPR12.native_cm_of_liu", "ERH.LiuPR12.native_totallyReal_of_liu"]))
    run(repo, out / "protected-config.log", ["git", "diff", "--exit-code", "--",
        "lean-toolchain", "lakefile.toml", "lake-manifest.json"])
    save(out / "result.json", {"accepted": False, "nativeProbePassed": True, "independentReplayPerformed": False,
        "lean": version, "probe": key, "sourceSha256": hashlib.sha256(raw).hexdigest(), "actualAxioms": actual})

def upstream(repo, out, key):
    pinned(repo)
    spec = PLAN["upstreamProbes"][key]
    version = output(repo, "lean", "--version")
    if "version 4.37.0-rc1" not in version:
        raise RuntimeError("Wrong upstream compiler: " + version)
    run(repo, out / "mathlib-cache.log", ["lake", "exe", "mathlib/cache", "get"])
    if output(repo / ".lake/packages/mathlib", "git", "rev-parse", "HEAD") != PLAN["upstream"]["mathlib"]:
        raise RuntimeError("Wrong upstream mathlib")
    if output(repo / ".lake/packages/TauCeti", "git", "rev-parse", "HEAD") != PLAN["upstream"]["tauCeti"]:
        raise RuntimeError("Wrong Tau Ceti")
    run(repo, out / "tauceti-cache.log", ["python3", "scripts/tauceti-cache-get.py"])
    # Only dependency caches are restored. The selected Liu source closure is built here.
    run(repo, out / "build.log", ["lake", "build", "+" + spec["root"]])
    if re.search(r"sorryAx|declaration uses .sorry.", (out / "build.log").read_text(errors="replace"), re.I):
        raise RuntimeError("Sorry in selected build")
    caller = out / "Audit.lean"
    caller.write_text("import " + spec["root"] + "\n" +
        "".join("#print axioms " + n + "\n" for n in spec["names"]), encoding="utf-8")
    run(repo, out / "audit.log", ["lake", "env", "lean", str(caller)])
    actual = audit(out / "audit.log", spec["names"])
    save(out / "result.json", {"accepted": False, "sourceBuildPassed": True, "namedAxiomsPassed": True,
        "independentReplayPerformed": False, "probe": key, "lean": version, "actualAxioms": actual})
    prefix = Path(output(repo, "lean", "--print-prefix")) / "bin"
    export = out / "proof.ndjson"
    with export.open("wb") as f, (out / "export-error.log").open("wb") as err:
        rc = subprocess.run(["lake", "env", str(prefix / "leanexport"), spec["root"], "--", *spec["names"]],
                            cwd=repo, stdout=f, stderr=err).returncode
    if rc or not export.stat().st_size:
        raise RuntimeError("Named proof export unavailable or failed; source build receipt retained")
    run(repo, out / "replay.log", [str(prefix / "leanchecker"), "--from-export", str(export)])
    if "Lean default kernel accepts the solution" not in (out / "replay.log").read_text(errors="replace"):
        raise RuntimeError("Missing independent replay acceptance marker")
    save(out / "result.json", {"accepted": False, "sourceBuildPassed": True, "namedAxiomsPassed": True,
        "independentReplayPerformed": True, "independentReplayPassed": True, "probe": key,
        "lean": version, "actualAxioms": actual, "exportSha256": hashlib.file_digest(export.open("rb"), "sha256").hexdigest()})

def main():
    p = argparse.ArgumentParser()
    p.add_argument("mode", choices=["harvest", "native", "upstream"])
    p.add_argument("--probe")
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    repo, out = a.repo.resolve(), a.out.resolve()
    if out == repo or out.is_relative_to(repo):
        raise RuntimeError("Results must be outside source checkout")
    out.mkdir(parents=True, exist_ok=False)
    snapshots()
    if a.mode == "harvest":
        harvest(repo, out)
    elif a.mode == "native":
        native(repo, out, a.probe)
    else:
        upstream(repo, out, a.probe)

if __name__ == "__main__":
    main()
