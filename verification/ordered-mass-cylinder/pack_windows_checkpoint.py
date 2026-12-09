#!/usr/bin/env python3
"""Preserve verified ordered-mass Windows modules without compiling them again."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def sha256(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024*1024), b""):
            h.update(block)
    return h.hexdigest()

def blob_bytes(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()

def git_blob(path):
    return blob_bytes(path.read_bytes())

def source_identity(path, expected):
    raw = path.read_bytes()
    if blob_bytes(raw) == expected:
        return "exact"
    # Git's canonical text may be LF even if Windows stored CRLF or a UTF-8 BOM.
    # Do not normalize whitespace, token text, or any other source differences.
    if raw.startswith(b"\xef\xbb\xbf"):
        raw = raw[3:]
    if blob_bytes(raw.replace(b"\r\n", b"\n")) == expected:
        return "utf8-bom-or-crlf"
    return None

def read_log(path):
    raw = path.read_bytes()
    if raw.startswith((b"\xff\xfe", b"\xfe\xff")):
        return raw.decode("utf-16")
    try:
        return raw.decode("utf-8-sig")
    except UnicodeDecodeError:
        return raw.decode("cp437")

def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")

def invoke(cmd, *, cwd=None, capture=False):
    print(">", " ".join(map(str, cmd)), flush=True)
    result = subprocess.run([str(x) for x in cmd], cwd=cwd, check=True,
                            stdout=subprocess.PIPE if capture else None,
                            stderr=subprocess.PIPE if capture else None,
                            encoding="utf-8", errors="replace")
    return result.stdout.strip() if capture else None

def git_head(directory):
    return invoke(["git","-C",directory,"rev-parse","HEAD"], capture=True)

def valid_log(text, names, allowed):
    require("sorryAx" not in text and "declaration uses 'sorry'" not in text, "Rejected axiom")
    require(not re.search(r"(?m)^.*:\d+:\d+:\s*(?:error|warning):", text),
            "Compiler diagnostics present")
    for name in names:
        matches = re.findall(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]", text)
        none = text.count("'"+name+"' does not depend on any axioms")
        require(len(matches)+none == 1, "Missing or duplicate axiom report: "+name)
        if matches:
            require({x.strip() for x in matches[0].split(",") if x.strip()} <= allowed,
                    "Unexpected axiom in "+name)

def object_files(directory, name):
    return sorted(p for p in directory.glob(name+".*") if p.is_file() and
                  (p.name.startswith(name+".olean") or
                   p.suffix in {".ilean",".ir"}))

def all_objects(directory):
    return sorted(p for p in directory.rglob("*") if p.is_file() and
                  (".olean" in p.name or p.suffix in {".ilean",".ir"}))

def checked_copy(src, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    h = sha256(src)
    shutil.copyfile(src,dest)
    require(sha256(dest)==h and sha256(src)==h, "Copy/hash mismatch: "+str(src))
    return h

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=Path, default=Path.home()/"ERH-Local")
    ap.add_argument("--index", type=Path, required=True)
    ap.add_argument("--upload", action="store_true")
    args = ap.parse_args()
    root = args.root.resolve()
    idx = json.loads(args.index.read_text(encoding="utf-8-sig"))
    mods = idx["modules"]
    require(len(mods)==13 and len({m["name"] for m in mods})==13,"Unexpected module index")
    allowed = set(idx["allowed_axioms"])
    results = root/"RESULTS"
    runs = sorted((p for p in results.glob("ordered-mass-*")
                   if p.is_dir() and (p/"source").is_dir() and (p/"objects").is_dir()),
                  key=lambda p:p.name, reverse=True)

    def receipt(run,name):
        p=run/(name+".replay.log")
        return p.is_file() and read_log(p).strip()=="KERNEL_REPLAY "+name

    latest=next((r for r in runs if r.name.startswith("ordered-mass-crossing-")
                 and receipt(r,"CylinderCrossingBand") and receipt(r,"CylinderExcursionBridge")
                 and (r/"lean-path.txt").is_file()),None)
    require(latest is not None,"No accepted crossing/excursion run found")
    roots=[Path(p).resolve() for p in read_log(latest/"lean-path.txt").strip().split(";") if p.strip()]
    require(roots and all(p.is_dir() for p in roots),"Provider path missing")

    def relpath(p):
        try: return str(p.resolve().relative_to(root)).replace("\\","/")
        except ValueError:
            try: return "$HOME/"+str(p.resolve().relative_to(Path.home().resolve())).replace("\\","/")
            except ValueError: return p.name

    def redact(s):
        s=re.sub(re.escape(str(root)), "<ERH_LOCAL>", s, flags=re.I)
        s=re.sub(re.escape(str(Path.home())), "<USER_HOME>", s, flags=re.I)
        return s

    def effective(name):
        return next((p/(name+".olean") for p in roots if (p/(name+".olean")).is_file()),None)

    checkout=root/("source-"+idx["base_checkout"])
    packages=checkout/".lake"/"packages"
    revisions={"base":git_head(checkout),
               "mathlib":git_head(packages/"mathlib"),
               "GRH":git_head(packages/"GRH")}
    require(revisions["base"]==idx["base_checkout"],"Wrong base checkout")
    require(revisions["mathlib"]==idx["mathlib_commit"],"Wrong Mathlib commit")
    require(revisions["GRH"]==idx["grh_commit"],"Wrong GRH commit")
    version=invoke(["elan","run",idx["toolchain"],"lean","--version"],capture=True)
    require("4.35.0" in version and idx["lean_commit"][:12] in version,
            "Unexpected Lean version/commit: "+version)
    historical=results/idx["historical_provider"]
    historical_roots=[historical/"namespace-imports",historical/"objects"]
    require(all(p.resolve() in roots for p in historical_roots),
            "Expected historical provider layers missing from accepted path")

    stamp=datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%d-%H%M%SZ")
    tag="ordered-mass-13-"+idx["source_commit"][:7]+"-"+stamp+"-windows"
    out=results/tag
    out.mkdir(exist_ok=False)
    stage=out/"payload"
    stage.mkdir()
    archive=out/(tag+".7z")
    checkpoint={"schema":1,"source_commit":idx["source_commit"],"tag":tag,
                "lean_version":version,"dependency_revisions":revisions,
                "historical_release":idx["historical_release"],
                "accepted_window_run":latest.name,
                "original_provider_order":[relpath(p) for p in roots],
                "modules":[],"direct_external_imports":{},
                "scope":"Proof-object overlay; not a complete dependency cache.",
                "validation":"Existing receipts and logs checked; no fresh kernel replay.",
                "logs":"UTF-8 normalized; local home and ERH root paths redacted."}
    checked_copy(args.index,stage/"checkpoint-index.json")
    checked_copy(Path(__file__),stage/"pack_windows_checkpoint.py")
    import_names=set()
    new_names={m["name"] for m in mods}
    all_checks=0

    for m in mods:
        name=m["name"]
        obj=effective(name)
        require(obj is not None,"No effective object: "+name)
        effective_files=object_files(obj.parent,name)
        object_hashes={p.name:sha256(p) for p in effective_files}
        require(name+".olean" in object_hashes,"Missing main object")
        selected=None
        rejected=[]
        print("PROVIDER",name,relpath(obj),flush=True)
        for run in runs:
            src=run/"source"/(name+".lean")
            log=run/(name+".build.log")
            orig=run/"objects"/(name+".olean")
            replay=run/(name+".replay.log")
            if not any(p.is_file() for p in (src,log,orig,replay)):
                continue
            why=[]
            for label,p in (("source",src),("build log",log),("main object",orig),
                            ("replay receipt",replay)):
                if not p.is_file():
                    why.append("missing "+label)
            if replay.is_file() and not receipt(run,name):
                why.append("invalid replay receipt: "+repr(read_log(replay).strip()[:200]))
            mode=source_identity(src,m["git_blob"]) if src.is_file() else None
            if src.is_file() and mode is None:
                why.append("source blob mismatch: "+git_blob(src)+" expected "+m["git_blob"])
            if orig.is_file() and sha256(orig)!=object_hashes[name+".olean"]:
                why.append("main object hash mismatch: "+sha256(orig)+" effective "+object_hashes[name+".olean"])
            for fn,h in object_hashes.items():
                if fn==name+".olean":
                    continue
                # The accepted LeanChecker object family must match exactly.
                # .ilean/.ir are auxiliary compiler outputs, not the replay receipt's
                # declaration object. Archive these only from the accepted build.
                if not fn.startswith(name+".olean"):
                    continue
                p=run/"objects"/fn
                if not p.is_file():
                    why.append("missing declaration companion "+fn)
                elif sha256(p)!=h:
                    why.append("declaration companion hash mismatch "+fn)
            if not why:
                try:
                    names=re.findall(r"^#print axioms (\S+)",src.read_text(encoding="utf-8-sig"),re.M)
                    require(len(names)==m["axiom_checks"] and len(set(names))==len(names),
                            "Unexpected axiom query count: "+name)
                    valid_log(read_log(log),names,allowed)
                except Exception as exc:
                    why.append(str(exc))
            if why:
                rejected.append({"run":run.name,"reasons":why})
                continue
            selected=(run,src,log,names,mode)
            break
        if selected is None:
            diagnostic={"module":name,"expected_source_blob":m["git_blob"],
                        "effective_provider":relpath(obj.parent),
                        "effective_object_hashes":object_hashes,"rejected":rejected,
                        "providers":[{"path":relpath(p),"hashes":{
                            q.name:sha256(q) for q in object_files(p,name)}}
                            for p in roots if (p/(name+".olean")).is_file()]}
            write_json(out/"provenance-failure.json",diagnostic)
            print(json.dumps(diagnostic,indent=2,ensure_ascii=False),flush=True)
            raise RuntimeError("No verified source/log/object match: "+name+
                               "; diagnostics: "+str(out/"provenance-failure.json"))
        run,src,log,names,mode=selected
        # Retain all declaration companions from the accepted run, and ensure
        # the effective provider and original agree on the whole declaration family.
        original_files=object_files(run/"objects",name)
        original_decl={p.name:sha256(p) for p in original_files
                       if p.name.startswith(name+".olean")}
        effective_decl={fn:h for fn,h in object_hashes.items()
                        if fn.startswith(name+".olean")}
        require(original_decl==effective_decl,
                "Declaration family incomplete or different for "+name+
                ": original="+str(sorted(original_decl))+" effective="+str(sorted(effective_decl)))
        # Preserve the original auxiliary outputs, if present, not unrelated copies.
        effective_files=original_files
        object_hashes={p.name:sha256(p) for p in original_files}
        all_checks+=len(names)
        source_pin=run/"source-commit.txt"
        info={"name":name,"source_git_blob":m["git_blob"],"source_raw_git_blob":git_blob(src),
              "source_identity_mode":mode,"source_sha256":sha256(src),
              "reported_build_commit":m["reported_build_commit"],
              "recorded_build_commit":read_log(source_pin).strip() if source_pin.is_file() else None,
              "accepted_run":run.name,"effective_provider":relpath(obj.parent),
              "object_sha256":object_hashes,"axiom_checks":names,"replay":m["reported_replay"],
              "original_build_log_sha256":sha256(log),
              "original_replay_log_sha256":sha256(run/(name+".replay.log"))}
        checked_copy(src,stage/"source"/src.name)
        for p in effective_files:
            require(checked_copy(p,stage/"objects"/p.name)==object_hashes[p.name],
                    "Effective object changed during packaging")
        for p in (log,run/(name+".replay.log")):
            dest=stage/"logs"/p.name
            dest.parent.mkdir(exist_ok=True)
            dest.write_text(redact(read_log(p)),encoding="utf-8")
        import_names.update(re.findall(r"^import (\S+)",src.read_text(encoding="utf-8-sig"),re.M))
        checkpoint["modules"].append(info)
        print("ACCEPTED",name,len(names),"axiom queries",mode,flush=True)

    require(all_checks==sum(m["axiom_checks"] for m in mods),"Query total mismatch")
    checkpoint["named_axiom_checks"]=all_checks

    for helper in idx["helpers"]:
        name=helper["name"]
        p=latest/"source"/name
        require(p.is_file() and source_identity(p,helper["git_blob"]) is not None,
                "Validation helper mismatch: "+name)
        checked_copy(p,stage/"source"/name)
    for p in (checkout/"lean-toolchain",checkout/"lake-manifest.json"):
        require(p.is_file(),"Missing pinned dependency metadata: "+p.name)
        checked_copy(p,stage/"dependencies"/p.name)

    for package in sorted(packages.iterdir()):
        if package.is_dir() and (package/".git").exists():
            revisions.setdefault(package.name,git_head(package))
    for name in sorted(import_names-new_names):
        rel=Path(*name.split(".")).with_suffix(".olean")
        p=next((d/rel for d in roots if (d/rel).is_file()),None)
        require(p is not None,"Unresolved direct import: "+name)
        checkpoint["direct_external_imports"][name]={"provider":relpath(p.parent),
              "files":{f.name:sha256(f) for f in object_files(p.parent,p.stem)}}

    for layer in historical_roots:
        objects=all_objects(layer)
        require(objects,"Empty historical layer: "+str(layer))
        for p in objects:
            checked_copy(p,stage/"historical"/layer.name/p.relative_to(layer))
        print("PRESERVED HISTORICAL LAYER",layer.name,len(objects),"files",flush=True)

    # Keep the archived historical layers in their original relative order.
    # The new flattened overlay contains only the verified flat research modules.
    research_roots={Path(root/entry["effective_provider"]).resolve() for entry in checkpoint["modules"]}
    restore=[]
    added=False
    for p in roots:
        if p in research_roots:
            if not added:
                restore.append("$CHECKPOINT/objects")
                added=True
        elif p in [x.resolve() for x in historical_roots]:
            restore.append("$CHECKPOINT/historical/"+p.name)
        elif p.is_relative_to(results) and p.name in {"objects","verified-provider"}:
            # Reject an unexpected result layer with additional effective module files.
            extras=[f for f in all_objects(p) if f.name.split(".")[0] not in new_names]
            require(not extras,"Unexpected external modules in research provider "+str(p))
            if not added:
                restore.append("$CHECKPOINT/objects")
                added=True
        else:
            restore.append("$ERH_LOCAL/"+relpath(p))
    checkpoint["restore_provider_order"]=restore
    write_json(stage/"checkpoint.json",checkpoint)
    hashes={p.relative_to(stage).as_posix():sha256(p)
            for p in sorted(stage.rglob("*")) if p.is_file()}
    write_json(stage/"files.sha256.json",hashes)
    for rel,h in hashes.items():
        require(sha256(stage/rel)==h,"Staged file changed: "+rel)

    seven=shutil.which("7z") or shutil.which("7z.exe")
    if not seven:
        candidate=Path(os.environ.get("ProgramFiles",r"C:\Program Files"))/"7-Zip"/"7z.exe"
        if candidate.is_file(): seven=str(candidate)
    require(seven,"7-Zip not installed; validated payload retained at "+str(stage))
    invoke([seven,"a","-t7z","-mx=3","-mmt=1",archive,"."],cwd=stage)
    invoke([seven,"t","-mmt=1",archive])
    digest=sha256(archive)
    sha_file=out/(tag+".sha256.txt")
    sha_file.write_text(digest+"  "+archive.name+"\n",encoding="ascii")
    public_manifest=out/"checkpoint.json"
    checked_copy(stage/"checkpoint.json",public_manifest)
    require(sha256(archive)==digest,"Archive changed")
    print("ARCHIVE VERIFIED",archive,archive.stat().st_size,digest,flush=True)

    if args.upload:
        gh=shutil.which("gh") or shutil.which("gh.exe")
        require(gh,"GitHub CLI unavailable; local archive preserved")
        notes=out/"release-notes.txt"
        notes.write_text(
            "Windows ordered-mass research checkpoint: 13 verified module receipts and "
            +str(all_checks)+" named axiom queries. Source "+idx["source_commit"]+
            ". Lean 4.35.0; pinned external dependencies. No fresh replay performed by packer. "
            "Cofinal arithmetic estimate remains open. Archive is an overlay, not a standalone installation. "
            "SHA-256: "+digest+"\n",encoding="utf-8")
        repo=idx["repository"]
        invoke([gh,"release","create",tag,archive,sha_file,public_manifest,
                "--repo",repo,"--target",idx["source_commit"],"--title",tag,
                "--notes-file",notes,"--prerelease"])
        release=json.loads(invoke([gh,"api","repos/"+repo+"/releases/tags/"+tag],capture=True))
        assets={a["name"]:a for a in release["assets"]}
        for p in (archive,sha_file,public_manifest):
            a=assets.get(p.name)
            require(a is not None and a["size"]==p.stat().st_size and
                    a.get("digest")=="sha256:"+sha256(p),
                    "Remote asset digest not confirmed: "+p.name)
        write_json(out/"upload-receipt.json",{"url":release["html_url"],"tag":tag,
                   "archive_sha256":digest,"remote_assets":{p.name:assets[p.name]["digest"]
                    for p in (archive,sha_file,public_manifest)}})
        print("GITHUB CHECKPOINT VERIFIED",release["html_url"],flush=True)
    print("RESULT DIRECTORY:",out,flush=True)

if __name__=="__main__":
    try:
        main()
    except Exception as exc:
        print("CHECKPOINT STOPPED:",exc,file=sys.stderr)
        sys.exit(1)
