#!/usr/bin/env python3
"""Reuse only the independently audited field-input directory from run 48262898553."""
from pathlib import Path, PurePosixPath
import argparse, json, os, shutil, stat, sys, zipfile
from field_inputs import project_closure, digest, check_base, execute, replay, ROOT

ARTIFACT_SHA = "b40be7306fbc49b765eaa3c799612d9d3e881c1f394ee84e5b851cb816ea4187"
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--archive",type=Path,required=True)
    ap.add_argument("--out",type=Path,required=True)
    a=ap.parse_args()
    out=a.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    if digest(a.archive)!=ARTIFACT_SHA:
        raise RuntimeError("field-input evidence archive digest mismatch")
    with zipfile.ZipFile(a.archive) as z:
        seen=set()
        for info in z.infolist():
            p=PurePosixPath(info.filename)
            if not p.parts or p.parts[0]!="field-inputs":
                continue
            if p.is_absolute() or ".." in p.parts or stat.S_ISLNK(info.external_attr >> 16):
                raise RuntimeError("unsafe archive member")
            if info.filename in seen:
                raise RuntimeError("duplicate archive member")
            seen.add(info.filename)
            if info.is_dir():
                continue
            dest=out.joinpath(*p.parts[1:])
            dest.parent.mkdir(parents=True,exist_ok=True)
            with z.open(info) as src, dest.open("wb") as f:
                shutil.copyfileobj(src,f)
    if (out/"FIELD_INPUTS_PASS").read_text().strip()!="Discriminant23ClassLogDerivative":
        raise RuntimeError("missing successful field-input stage")
    version=check_base()
    if (out/"compiler.txt").read_text().strip()!=version:
        raise RuntimeError("field-input compiler mismatch")
    plan=project_closure()
    saved=json.loads((out/"source-closure.json").read_text())
    records=json.loads((out/"build-records.json").read_text())
    if plan!=saved or set(records)!=set(plan):
        raise RuntimeError("field-input source closure or completed records differ")
    objects=out/"objects"
    for m,p in plan.items():
        r=records[m]
        if r["sourceSha256"]!=p["sha256"] or r["imports"]!=p["imports"]:
            raise RuntimeError("field-input record mismatch: "+m)
        stem=m.replace(".","/")
        expected=r["objects"]
        if stem+".olean" not in expected:
            raise RuntimeError("missing object record: "+m)
        for rel,h in expected.items():
            if rel not in {stem+s for s in (".olean",".olean.private",".olean.server",".ir",".ir.sig")}:
                raise RuntimeError("object outside selected module: "+rel)
            if digest(objects/rel)!=h:
                raise RuntimeError("object digest mismatch: "+rel)
    env=os.environ.copy()
    env["LEAN_PATH"]=str(objects)+os.pathsep+env.get("LEAN_PATH","")
    log=out/"recheck"/"field-inputs.axioms.log"
    execute(["lean","-j1","-M10000","--tstack=400000",out/"AuditFieldInputs.lean"],log,env,True)
    execute([sys.executable,ROOT/"verification/ordered-mass-cylinder/verify_axioms.py",out/"AuditFieldInputs.lean",log],
             out/"recheck"/"allowlist.log",env)
    for m in ("Discriminant23EulerFrobenius","Discriminant23RationalLogRegroup","Discriminant23ClassLogDerivative"):
        replay(m,objects.joinpath(*m.split(".")).with_suffix(".olean"),out/"recheck"/m,env,10000)
    (out/"RESTORE_RECHECK_PASS").write_text(str(len(plan))+"\n")
    print("RESTORE_RECHECK_PASS",len(plan),flush=True)

if __name__=="__main__":
    main()
