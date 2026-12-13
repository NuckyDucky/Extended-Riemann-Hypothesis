"""Extend authenticated supplier objects using exact historic source pins.

No guessed module providers: registered modules have their pinned source path,
hash, imports, library owner, and flags checked. Explicit historical extra
sources have their Git blob and import list checked. Existing supplier objects
are taken only from the already authenticated archives.
"""
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys, tomllib

ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent

def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def extend_historical(roots, extra, merged, out, env):
    sys.path.insert(0,str(ROOT/"verification/external-research"))
    from replay_library import imports,execute,replay
    manifest=json.loads((ROOT/"verification/stable-prime-horn-all-ranks/pinned-inputs.json").read_text())
    registered=manifest["publicSources"]
    libraries={x["name"]:x for x in tomllib.loads((ROOT/"lakefile.toml").read_text())["lean_lib"]}
    if any(m.startswith("Development.") or m.startswith("Formalism.") for m in roots) or any(
        not (ROOT/r["source"]).is_file() and r["source"].startswith(".lake/verified-source/landau/")
        for m,r in registered.items() if m.startswith("Development.")):
        subprocess.run([sys.executable,str(ROOT/"verification/stable-discriminant23-frontier/fetch_landau.py")],cwd=ROOT,check=True)
    records={}
    active=set()
    def visit(m):
        if m.split(".")[0] in {"Mathlib","Lean","Init","Std"}:
            return
        if m in records:
            return
        if m in active:
            raise RuntimeError("historical dependency cycle "+m)
        active.add(m)
        if m in extra:
            e=extra[m]
            src=ROOT/e["source"]
            blob=subprocess.check_output(["git","hash-object",str(src)],cwd=ROOT,text=True).strip()
            if blob!=e["blob"] or imports(src)!=e["imports"]:
                raise RuntimeError("historical explicit source pin mismatch "+m)
            ds=e["imports"]
            flags=["-DautoImplicit=false","-DwarningAsError=false","--tstack=400000","-DmaxHeartbeats=4000000"]
        elif m in registered:
            r=registered[m]
            src=ROOT/r["source"]
            if not src.is_file() or sha(src)!=r["sha256"] or imports(src)!=r["imports"]:
                raise RuntimeError("historical registered source pin mismatch "+m)
            ds=r["imports"]
            lib=libraries[r["library"]]
            sr=ROOT/lib.get("srcDir",".")
            if sr.joinpath(*m.split(".")).with_suffix(".lean")!=src:
                raise RuntimeError("historical registered source owner mismatch "+m)
            flags=[f for f in lib.get("moreLeanArgs",[]) if not re.fullmatch(r"-[jM]\d+",f)]
            flags.append("--tstack=65536")
        else:
            raise RuntimeError("historical source provider absent: "+m)
        for d in ds:
            visit(d)
        obj=merged.joinpath(*m.split(".")).with_suffix(".olean")
        if obj.is_file():
            origin="authenticated supplier object"
        else:
            sr=src
            for _ in m.split("."):
                sr=sr.parent
            if sr.joinpath(*m.split(".")).with_suffix(".lean")!=src:
                raise RuntimeError("historical module address mismatch "+m)
            obj.parent.mkdir(parents=True,exist_ok=True)
            execute(["lean","-j1","-M10000",*flags,f"--root={sr}","-o",obj,src],
                out/"historical-logs"/(m+".build.log"),env,True)
            origin="exact historical source compilation"
        records[m]={"source":str(src.relative_to(ROOT)),"sourceSha256":sha(src),
                    "imports":ds,"origin":origin,"objectSha256":sha(obj)}
        active.remove(m)
        (out/"historical-suppliers.json").write_text(json.dumps(records,indent=2)+"\n")
    for m in roots:
        visit(m)
        obj=merged.joinpath(*m.split(".")).with_suffix(".olean")
        replay(m,obj,out/"historical-root-replays"/m,env,10000)
        print("HISTORICAL_ROOT_REPLAY_PASS",m,flush=True)
    print("HISTORICAL_SUPPLIERS_PASS",len(records),flush=True)
