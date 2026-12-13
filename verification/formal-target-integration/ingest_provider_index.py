"""Read the actual preserved provider records, not source-name approximations."""
from pathlib import Path
import argparse
import hashlib
import json
import sqlite3
import subprocess
from itertools import zip_longest

HERE = Path(__file__).resolve().parent
P = json.loads((HERE/"completed-provider-inputs.json").read_text())["providerIndex"]

def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def load(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))

def lines(path):
    with path.open(encoding="utf-8-sig") as f:
        for line in f:
            yield json.loads(line)

def key(row):
    return row["module"], row["name"]

def blob(path):
    b = path.read_bytes()
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()

def run(assets, out):
    out.mkdir(parents=True, exist_ok=False)
    for pin in (P["archive"], P["checksumManifest"]):
        f = assets/pin["name"]
        need(f.stat().st_size==pin["bytes"] and sha(f)==pin["sha256"],
             "Pinned release asset mismatch: "+f.name)
    archive=assets/P["archive"]["name"]
    need((assets/P["checksumManifest"]["name"]).read_text(encoding="utf-8-sig").split()
         == [P["archive"]["sha256"],archive.name], "Archive manifest differs")
    root=out/"extracted"
    subprocess.run(["7z","t",str(archive)],check=True)
    subprocess.run(["7z","x","-y","-o"+str(root),str(archive)],check=True)
    summary=load(root/"summary.json")
    final=root/P["tag"]
    completion=load(final/"completion.json")
    modules=set(summary["requestedModules"])
    need(summary["schema"]=="erh-local-provider-index-v2" and
         len(modules)==P["modules"] and modules==set(summary["importedSourceModules"]) and
         not summary["notImportedSourceModules"] and summary["missingTheoremBodies"]==0 and
         summary["incompleteDependencyScans"]==P["repaired"] and
         summary["declarationCount"]==P["declarations"] and summary["theoremCount"]==P["theorems"],
         "Original index summary differs")
    need(completion["schema"]=="erh-complete-provider-index-v1" and
         completion["declarations"]==P["declarations"] and completion["theorems"]==P["theorems"] and
         completion["repairedDeclarations"]==P["repaired"] and completion["incompleteDependencyScans"]==0,
         "Completion summary differs")
    need(all(r["proofAcceptanceIssued"] is False and r["independentKernelReplayPerformed"] is False
             for r in (summary,completion)), "Index cannot issue proof acceptance")
    repair_dirs=[x for x in root.glob("repair-*") if (x/"summary.json").is_file()]
    need(len(repair_dirs)==1, "Expected one completed repair")
    repair=repair_dirs[0]
    need(blob(root/"ProviderIndex.lean")==P["indexerBlob"] and
         blob(repair/"ProviderIndexRepair.lean")==P["repairBlob"], "Indexer source changed")
    old={key(r):r for r in load(repair/"original-incomplete.json")}
    new={key(r):r for r in lines(repair/"repairs.jsonl")}
    need(len(old)==len(new)==P["repaired"] and old.keys()==new.keys(), "Repair coverage differs")
    for k,r in new.items():
        prev=old[k]
        need(r["dependencyTraversalComplete"] and not prev["dependencyTraversalComplete"] and
             r["typeHash64"]==prev["typeHash64"] and r["levelParameters"]==prev["levelParameters"] and
             r["kind"]==prev["kind"] and r["valueAvailable"]==prev["valueAvailable"] and
             set(r["typeConstants"])==set(prev["typeConstants"]) and
             set(prev["valueConstants"])<=set(r["valueConstants"]) and
             set(prev["constructorRecursorConstants"])<=set(r["constructorRecursorConstants"]),
             "Repair changed identity or lost dependencies: "+repr(k))
    db=sqlite3.connect(out/"provider-dependencies.sqlite")
    db.executescript("""
    PRAGMA journal_mode=OFF;
    PRAGMA synchronous=OFF;
    CREATE TABLE declaration(id INTEGER PRIMARY KEY,module TEXT NOT NULL,name TEXT NOT NULL,
      kind TEXT NOT NULL,type_fingerprint TEXT NOT NULL,level_parameters TEXT NOT NULL,
      value_available INTEGER NOT NULL,UNIQUE(module,name));
    CREATE TABLE dependency(declaration_id INTEGER NOT NULL,kind TEXT NOT NULL,
      referenced_name TEXT NOT NULL);
    CREATE TABLE metadata(key TEXT PRIMARY KEY,value TEXT NOT NULL);
    """)
    seen=set()
    replaced=set()
    thms=0
    edge_count=0
    batch=[]
    def flush():
        nonlocal batch
        db.executemany("INSERT INTO dependency VALUES(?,?,?)",batch)
        batch=[]
    for ordinal,(before,after) in enumerate(zip_longest(
           lines(root/"declarations.jsonl"),lines(final/"declarations.complete.jsonl")),1):
        need(before is not None and after is not None,"Original and complete lengths differ")
        k=key(before)
        need(k not in seen and key(after)==k and k[0] in modules,"Declaration identity collision")
        seen.add(k)
        if k in new:
            need(before==old[k] and after==new[k],"Unexpected repaired row")
            replaced.add(k)
        else:
            need(before==after,"An unflagged row changed: "+repr(k))
        need(after["dependencyTraversalComplete"],"Incomplete final dependency record")
        if after["kind"]=="theorem":
            need(after["valueAvailable"],"Missing theorem body")
            thms+=1
        db.execute("INSERT INTO declaration VALUES(?,?,?,?,?,?,?)",
                   (ordinal,*k,after["kind"],after["typeHash64"],
                    json.dumps(after["levelParameters"],ensure_ascii=False),int(after["valueAvailable"])))
        for kind,field in (("type","typeConstants"),("value","valueConstants"),
                           ("constructor-recursor","constructorRecursorConstants")):
            values=after[field]
            need(len(values)==len(set(values)),"Duplicate constant edge in a row")
            batch.extend((ordinal,kind,v) for v in values)
            edge_count+=len(values)
        if len(batch)>=100000:
            flush()
        if ordinal%1000==0:
            db.commit()
            print("PROVIDER_GRAPH_INTAKE",ordinal,edge_count,flush=True)
    flush()
    need(len(seen)==P["declarations"] and thms==P["theorems"] and
         replaced==new.keys(),"Complete graph coverage mismatch")
    db.executescript("CREATE INDEX declaration_name ON declaration(name);"
                     "CREATE INDEX dependency_reverse ON dependency(referenced_name,kind);"
                     "CREATE INDEX dependency_forward ON dependency(declaration_id,kind);")
    # Names are lookup keys into the pinned environment, not proofs of
    # equivalence or of mathematical applicability. Keep all edges including
    # references outside the selected provider module inventory.
    receipt={"schema":"erh-provider-dependency-intake-v1","declarations":len(seen),
       "theorems":thms,"modules":len(modules),"repaired":len(replaced),
       "directDependencyReferences":edge_count,"incompleteDependencyScans":0,
       "archiveSha256":sha(archive),"originalIndexSha256":sha(root/"declarations.jsonl"),
       "completeIndexSha256":sha(final/"declarations.complete.jsonl"),
       "typeFingerprintsAreEqualityProofs":False,"proofAcceptanceIssued":False,
       "independentKernelReplayPerformed":False}
    db.executemany("INSERT INTO metadata VALUES(?,?)",
                    [(k,json.dumps(v)) for k,v in receipt.items()])
    db.commit()
    need(db.execute("PRAGMA quick_check").fetchone()[0]=="ok","Graph database failed integrity check")
    db.close()
    receipt["graphSha256"]=sha(out/"provider-dependencies.sqlite")
    (out/"intake.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print("PROVIDER_GRAPH_INTAKE_COMPLETE",json.dumps(receipt),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--assets",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    run(args.assets.resolve(),args.out.resolve())
