#!/usr/bin/env python3
"""Rebuild the new bridges from source using exact authenticated prior suppliers."""
import argparse, hashlib, json, os, pathlib, shutil, stat, subprocess, sys, zipfile

ROOT=pathlib.Path(__file__).resolve().parents[2]
HERE=pathlib.Path(__file__).resolve().parent
PLAN=json.loads((HERE/"gaussian-frobenius-plan.json").read_text())
OLD="c00eda679ba62ee0063e6fc9cc05ed604c686468"

def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)

def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def run(args,**kwargs):
    print("COMMAND"," ".join(map(str,args)),flush=True)
    subprocess.run(list(map(str,args)),check=True,**kwargs)

def unpack(archive,dest):
    with zipfile.ZipFile(archive) as z:
        seen=set()
        for info in z.infolist():
            p=pathlib.PurePosixPath(info.filename)
            require(not p.is_absolute() and ".." not in p.parts and not stat.S_ISLNK(info.external_attr>>16)
                    and info.filename not in seen,"unsafe or duplicate archive entry")
            seen.add(info.filename)
            if info.is_dir():
                continue
            dst=dest.joinpath(*p.parts)
            dst.parent.mkdir(parents=True,exist_ok=True)
            with z.open(info) as f,dst.open("wb") as g:
                shutil.copyfileobj(f,g)

def copy_tree_objects(src,dest):
    require(src.is_dir(),"missing object directory: "+str(src))
    for p in src.rglob("*"):
        if not p.is_file():
            continue
        q=dest/p.relative_to(src)
        q.parent.mkdir(parents=True,exist_ok=True)
        if q.exists():
            require(digest(q)==digest(p),"nonidentical shared object: "+str(p.relative_to(src)))
        else:
            os.link(p,q)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("target")
    ap.add_argument("--work",type=pathlib.Path,required=True)
    a=ap.parse_args()
    work=a.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    out=work/"evidence"
    out.mkdir(exist_ok=True)
    merged=work/"suppliers"
    merged.mkdir(exist_ok=True)
    target=next(x for x in PLAN["jobs"] if x["target"]==a.target)
    sys.path.insert(0,str(ROOT/"verification/external-research"))
    from replay_library import check_base
    (out/"compiler.txt").write_text(check_base()+"\n")
    (out/"input-pins.json").write_text(json.dumps({n:PLAN["artifacts"][n] for n in target["inputs"]},indent=2)+"\n")
    for name in target["inputs"]:
        p=PLAN["artifacts"][name]
        archive=work/(name+".zip")
        dest=work/name
        dest.mkdir(exist_ok=True)
        with archive.open("wb") as f:
            run(["gh","api","repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions/artifacts/"+str(p["id"])+"/zip"],stdout=f)
        require(digest(archive)==p["sha"],"artifact archive digest mismatch: "+name)
        unpack(archive,dest)
        archive.unlink()
        if p.get("field"):
            field=dest/"field-inputs"
            require((field/"FIELD_INPUTS_PASS").read_text().strip()=="Discriminant23ClassLogDerivative","missing fresh field receipt")
            records=json.loads((field/"build-records.json").read_text())
            require(len(records)==1023 and all(r["origin"]=="fresh compilation" for r in records.values()),
                    "fresh field census mismatch")
            for m,r in records.items():
                for rel,h in r["objects"].items():
                    require(digest(field/"objects"/rel)==h,"field object digest mismatch "+rel)
            app=dest/"field-application"
            run(["sha256sum","-c","SHA256SUMS"],cwd=app)
            require((app/"commit.txt").read_text().strip()==OLD,"field application revision mismatch")
            require((app/"source/Discriminant23HeatLandau.lean").read_bytes()==
                    (HERE/"Discriminant23HeatLandau.lean").read_bytes(),"field application source mismatch")
        else:
            run(["sha256sum","-c","SHA256SUMS"],cwd=dest)
            if "pass" in p:
                require((dest/"PASS").read_text().strip()==p["pass"],"external receipt mismatch")
            if "app" in p:
                m=p["app"]
                require((dest/"commit.txt").read_text().strip()==OLD,"adapter revision mismatch")
                require((dest/"source"/(m+".lean")).read_bytes()==(HERE/(m+".lean")).read_bytes(),"adapter source mismatch")
            if "head" in p:
                require((dest/"commit.txt").read_text().strip()==p["head"],"receiver revision mismatch")
        for d in p["dirs"]:
            copy_tree_objects(dest/d,merged)
        print("AUTHENTICATED_SUPPLIER",name,flush=True)
    env=dict(os.environ)
    env["LEAN_PATH"]=str(merged)+os.pathsep+env.get("LEAN_PATH","")
    if target.get("historicalRoots"):
        from historical_gaussian_suppliers import extend_historical
        extend_historical(target["historicalRoots"],PLAN.get("historicalSources",{}),merged,out,env)
    run(["bash",HERE/"compile_bridge.sh",a.target,out,*target["prereqs"]],cwd=ROOT,env=env)
    print("GAUSSIAN_FROBENIUS_APPLICATION_PASS",a.target,flush=True)

if __name__=="__main__":
    main()
