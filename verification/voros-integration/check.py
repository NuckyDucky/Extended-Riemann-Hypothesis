#!/usr/bin/env python3
"""Build five Voros modules and replay against compiled imports. No ERH endpoint changes."""
from __future__ import annotations
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
ALLOWED = {"propext","Classical.choice","Quot.sound"}
SOURCES = {
    "SuperZeta.Spectrum": ROOT/"stable-ports/lean-ideal73/SuperZeta/Spectrum.lean",
    "SuperZeta.Reference": ROOT/"lean-ideal73/SuperZeta/Reference.lean",
    **{m: HERE/(m+".lean") for m in ("VorosReferenceSplit","VorosShadowSpectrum","VorosGaussianBridge","VorosGridMoments","VorosPrimeKernel")},
}
def capture(command):
    return subprocess.check_output(command,cwd=HERE,text=True).strip()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path)
    p.add_argument("--imports",action="store_true")
    args=p.parse_args()
    if args.imports:
        imports=set()
        for src in SOURCES.values():
            for line in src.read_text(encoding="utf-8").splitlines():
                if line.startswith("import Mathlib"):
                    imports.add(line.split()[1])
        print(" ".join(sorted(imports)))
        return
    out=args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix="voros-"))
    out.mkdir(parents=True,exist_ok=True)
    srcdir=out/"src"; objects=out/"objects"
    srcdir.mkdir(exist_ok=True); objects.mkdir(exist_ok=True)
    version=capture(["lake","env","lean","--version"])
    if "version 4.35.0," not in version or LEAN_COMMIT not in version:
        raise RuntimeError("unexpected compiler "+version)
    revision=capture(["git","-C",str(HERE/".lake/packages/mathlib"),"rev-parse","HEAD"])
    if revision != MATHLIB: raise RuntimeError("unexpected Mathlib "+revision)
    env=os.environ.copy()
    env.update(json.loads(capture(["lake","env",sys.executable,"-c",
      "import os,json;print(json.dumps({k:os.environ.get(k,'') for k in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT']}))"])))
    env["LEAN_PATH"]=str(objects)+os.pathsep+env.get("LEAN_PATH","")
    env["LEAN_NUM_THREADS"]="1"
    lean=str(Path(capture(["lake","env","lean","--print-prefix"]))/"bin"/("lean.exe" if os.name=="nt" else "lean"))
    common=[lean,"-j1","-M6000","--tstack=400000","-DwarningAsError=true"]
    records=[]
    def run(cmd,log):
        with log.open("w",encoding="utf-8") as f:
            rc=subprocess.run(cmd,cwd=srcdir,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
        result=log.read_text(encoding="utf-8")
        print(result,flush=True)
        if rc or "sorryAx" in result or "declaration uses 'sorry'" in result:
            raise RuntimeError(f"failed {log.name}: {rc}")
        return result
    for module,original in SOURCES.items():
        rel=Path(*module.split("."))
        source=srcdir/rel.with_suffix(".lean"); source.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(original,source)
        obj=objects/rel.with_suffix(".olean"); obj.parent.mkdir(parents=True,exist_ok=True)
        body=source.read_text(encoding="utf-8")
        roots=re.findall(r"^#print axioms (\S+)",body,re.M) if module.startswith("Voros") else []
        if module.startswith("Voros") and (not roots or len(roots)!=len(set(roots))):
            raise RuntimeError("missing or duplicate theorem audit: "+module)
        output=run(common+["--root=.","-o",str(obj),str(source.relative_to(srcdir))],out/(module+".build.log"))
        used=set()
        for name in roots:
            match=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",output)
            if match:
                axioms={s.strip() for s in match.group(1).split(",") if s.strip()}
                if not axioms<=ALLOWED: raise RuntimeError("unapproved axioms "+str(axioms-ALLOWED))
                used.update(axioms)
            elif f"'{name}' does not depend on any axioms" not in output:
                raise RuntimeError("missing audit "+name)
        if module.startswith("Voros"):
            env["ERH_BATCH_MODULE"]=module; env["ERH_BATCH_OLEAN"]=str(obj)
            replay=ROOT/"verification/stable-prime-horn-all-ranks/ReplayOne.lean"
            result=run(common+[str(replay)],out/(module+".replay.log"))
            if result.strip()!=f"KERNEL_REPLAY {module}": raise RuntimeError("unexpected replay "+module)
        records.append({"module":module,"source":original.relative_to(ROOT).as_posix(),
          "sha256":hashlib.sha256(original.read_bytes()).hexdigest(),"theorems":roots,"axioms":sorted(used)})
        (out/"progress.json").write_text(json.dumps(records,indent=2)+"\n",encoding="utf-8")
    result={"status":"pass","lean":version,"mathlib":revision,"modules":records,
        "scope":"local module replay against compiled imports; analytic Voros formula and complete ERH are not replayed here"}
    (out/"result.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print("VOROS_INTEGRATION_PASS",sum(len(m["theorems"]) for m in records),flush=True)

if __name__=="__main__": main()
