#!/usr/bin/env python3
"""Build the exact field source closure, reusing only matching authenticated objects."""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tomllib, zipfile

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
PIN = ROOT / "verification/stable-prime-horn-all-ranks/pinned-inputs.json"
OLD_SHA = "8a87764d656c1729a22cc1591f5254b741ea368d1f32c702467d4fde507fe24a"
RECORD_SHA = "4d2356d3288cc9ee4dc1c08f1723ff9166461c5300ff8325062a3e8d6b413e51"
MANIFEST_SHA = "2d9bca3c1e1eec8b2d3fb0f62eb4b51950fae580af9d787ae6329d5e39632412"
sys.path.insert(0, str(ROOT / "verification/external-research"))
from replay_library import execute, checked, check_base, imports, replay

def digest_bytes(data):
    return hashlib.sha256(data).hexdigest()

def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def save(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")

def project_closure():
    sources = json.loads(PIN.read_text())["publicSources"]
    order, done, active = [], set(), set()
    def visit(m):
        if m in done:
            return
        if m.split(".")[0] in {"Mathlib", "Lean", "Init", "Std"}:
            return
        if m in active or m not in sources:
            raise RuntimeError("unresolved or cyclic source: " + m)
        active.add(m)
        for d in sources[m]["imports"]:
            visit(d)
        active.remove(m)
        done.add(m)
        order.append(m)
    visit("Discriminant23ClassLogDerivative")
    libs = {r["name"]: r for r in tomllib.loads((ROOT/"lakefile.toml").read_text())["lean_lib"]}
    result = {}
    for m in order:
        r = sources[m]
        src = ROOT/r["source"]
        if digest(src) != r["sha256"]:
            raise RuntimeError("current source differs from pinned public source: " + m)
        if imports(src) != r["imports"]:
            raise RuntimeError("source import list differs from pinned public source: " + m)
        lib = libs[r["library"]]
        source_root = ROOT/lib.get("srcDir",".")
        if source_root.joinpath(*m.split(".")).with_suffix(".lean") != src:
            raise RuntimeError("source owner differs: " + m)
        flags = [a for a in lib.get("moreLeanArgs",[]) if not re.fullmatch(r"-[jM]\d+",a)]
        flags.append("--tstack=65536")
        result[m] = dict(r, flags=flags)
    return result

def restore(zip_path, planned, objects, out, version):
    if digest(zip_path) != OLD_SHA:
        raise RuntimeError("retained Linux checkpoint archive digest mismatch")
    restored = {}
    with zipfile.ZipFile(zip_path) as z:
        names = z.namelist()
        if len(names) != len(set(names)):
            raise RuntimeError("duplicate members in checkpoint")
        rb = z.read("reinforcement-evidence/build-records.json")
        mb = z.read("reinforcement-evidence/manifest.json")
        if digest_bytes(rb) != RECORD_SHA or digest_bytes(mb) != MANIFEST_SHA:
            raise RuntimeError("retained completed record digest mismatch")
        records, manifest = json.loads(rb), json.loads(mb)
        pins = json.loads((ROOT/"lake-manifest.json").read_text())
        def pkg(m):
            return {p["name"]:(p.get("url"),p.get("rev")) for p in m["packages"]}
        same = (manifest.get("lean") == version and
                manifest.get("mathlib") == "56a005855ea17e0b0958f73ec801ae140b0a1679" and
                manifest.get("lean-toolchainSha256") == digest(ROOT/"lean-toolchain") and
                pkg(manifest["manifestPins"]) == pkg(pins))
        if not same:
            print("CHECKPOINT_NOT_REUSED: environment pins differ; fresh pinned build", flush=True)
            return restored
        for m,p in planned.items():
            r = records.get(m,{})
            args = r.get("compilerArguments",[])
            flags = [a for a in args[:-4] if not re.fullmatch(r"-[jM]\d+",a)]
            if (r.get("kind") != "registered" or r.get("sourceSha256") != p["sha256"]
                or r.get("imports") != p["imports"] or flags != p["flags"]
                or any(d in planned and d not in restored for d in p["imports"])):
                continue
            stem = m.replace(".","/")
            expected = r.get("objects",{})
            allowed = {stem+s for s in (".olean",".olean.private",".olean.server")}
            if stem+".olean" not in expected or not set(expected)<=allowed:
                raise RuntimeError("invalid object scope for "+m)
            payloads = dict(expected)
            for suffix in (".ir",".ir.sig"):
                rel=stem+suffix
                if "reinforcement-objects/"+rel in names:
                    payloads[rel]=digest_bytes(z.read("reinforcement-objects/"+rel))
            for rel,h in payloads.items():
                data=z.read("reinforcement-objects/"+rel)
                if digest_bytes(data)!=h:
                    raise RuntimeError("compiled object digest mismatch "+rel)
                dest=objects/rel
                dest.parent.mkdir(parents=True,exist_ok=True)
                dest.write_bytes(data)
            restored[m]={"sourceSha256":p["sha256"],"imports":p["imports"],
                         "objects":payloads,"origin":"pinned Linux checkpoint"}
    save(out/"restored.json",restored)
    print("RESTORED_CLOSED_MODULES",len(restored),flush=True)
    return restored

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--out",type=Path,required=True)
    mode=ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--checkpoint",type=Path)
    mode.add_argument("--fresh",action="store_true")
    ap.add_argument("--memory",type=int,default=10000)
    a=ap.parse_args()
    out=a.out.resolve()
    objects=out/"objects"
    objects.mkdir(parents=True,exist_ok=True)
    (out/"logs").mkdir(exist_ok=True)
    version=check_base()
    (out/"compiler.txt").write_text(version+"\n")
    planned=project_closure()
    save(out/"source-closure.json",planned)
    print("FIELD_SOURCE_CLOSURE",len(planned),flush=True)
    if a.fresh:
        if any(objects.iterdir()):
            raise RuntimeError("fresh field build requires an empty project object directory")
        records={}
        print("FRESH_FIELD_BUILD_NO_PROJECT_CHECKPOINT",flush=True)
    else:
        records=restore(a.checkpoint,planned,objects,out,version)
    save(out/"build-records.json",records)
    env=os.environ.copy()
    env["LEAN_PATH"]=str(objects)+os.pathsep+env.get("LEAN_PATH","")
    env["LEAN_NUM_THREADS"]="1"
    for m,p in planned.items():
        if m in records:
            continue
        src=ROOT/p["source"]
        obj=objects.joinpath(*m.split(".")).with_suffix(".olean")
        obj.parent.mkdir(parents=True,exist_ok=True)
        source_root=src
        for _ in m.split("."):
            source_root=source_root.parent
        print("BUILD_START",m,flush=True)
        execute(["lean","-j1",f"-M{a.memory}",*p["flags"],f"--root={source_root}",
                 "-o",obj,src],out/"logs"/(m+".build.log"),env,True)
        if not obj.is_file():
            raise RuntimeError("missing object "+m)
        parts={str(q.relative_to(objects)):digest(q) for q in
               (obj,Path(str(obj)+".private"),Path(str(obj)+".server"),
                obj.with_suffix(".ir"),Path(str(obj.with_suffix(".ir"))+".sig")) if q.is_file()}
        records[m]={"sourceSha256":p["sha256"],"imports":p["imports"],
                    "objects":parts,"origin":"fresh compilation"}
        save(out/"build-records.json",records)
        print("BUILD_PASS",m,flush=True)
    # Recheck the exact public declaration types and axiom dependencies.
    audit=out/"AuditFieldInputs.lean"
    exports=["FieldTarget.discriminant23_classFactor_rationalLogDeriv_hasSum",
             "FieldTarget.discriminant23_unramifiedLogDerivCoeff_bound",
             "FieldTarget.discriminant23_unramifiedLogDerivCoeff_im",
             "FieldTarget.discriminant23_classFactor_entire",
             "FieldTarget.discriminant23_classFactor_zero_iff_fold",
             "FieldTarget.discriminant23_fullLogDerivCoeff_primePower",
             "FieldTarget.discriminant23_rationalEulerLogCoeff_eq_trace"]
    audit.write_text("import Discriminant23ClassLogDerivative\n"+
                     "".join("#check @"+x+"\n#print axioms "+x+"\n" for x in exports))
    log=out/"logs"/"field-inputs.axioms.log"
    execute(["lean","-j1",f"-M{a.memory}","--tstack=400000",audit],log,env,True)
    execute([sys.executable,ROOT/"verification/ordered-mass-cylinder/verify_axioms.py",audit,log],
             out/"logs"/"allowlist.log",env)
    for m in ("Discriminant23EulerFrobenius","Discriminant23RationalLogRegroup","Discriminant23ClassLogDerivative"):
        scoped=out/"replays"/m
        replay(m,objects.joinpath(*m.split(".")).with_suffix(".olean"),scoped,env,a.memory)
    (out/"FIELD_INPUTS_PASS").write_text("Discriminant23ClassLogDerivative\n")
    print("FIELD_INPUTS_PASS",flush=True)

if __name__=="__main__":
    main()
