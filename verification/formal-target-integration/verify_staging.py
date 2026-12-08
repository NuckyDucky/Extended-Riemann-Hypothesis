"""Verify first-pass source staging against exact branch/tree identities.

These are source transfer checks only, not compilation or proof acceptance.
"""
from pathlib import Path
import json
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def tree(commit):
    raw = subprocess.check_output(["git","-C",str(REPO),"ls-tree","-r","-z","--full-tree",commit])
    result = {}
    for item in raw.split(b"\0"):
        if item:
            meta, path = item.split(b"\t",1)
            mode, kind, sha = meta.decode("ascii").split()
            result[path.decode("utf-8","surrogateescape")] = (mode,kind,sha)
    return result

def main():
    plan = json.loads((HERE/"first-pass-migration.json").read_text())
    base = tree(plan["mainBase"])
    current = tree("HEAD")
    trees = {pin["commit"]:tree(pin["commit"]) for pin in plan["pins"]}
    staged = plan["stage"]
    deferred = plan["secondPass"]
    require(len(staged)==62 and len(deferred)==74,"Initial migration plan coverage changed")
    require(len({r["path"] for r in staged+deferred})==len(staged)+len(deferred),"Duplicate migration path")
    for row in staged:
        path = row["path"]
        identity = (row["mode"],row["type"],row["sha"])
        require(path not in base and not path.startswith(".github/workflows/"),
                "Non-additive or active workflow path: "+path)
        require(current.get(path)==identity,"Staged blob changed: "+path)
        require(bool(row["origins"]),"Missing origin: "+path)
        for origin in row["origins"]:
            require(trees[origin["commit"]].get(path)==identity,"Origin mismatch: "+path)
        for t in trees.values():
            require(path not in t or t[path]==identity,"Another pinned revision differs: "+path)
    for row in deferred:
        path=row["path"]
        require(current.get(path)==base.get(path),"Deferred path was silently changed: "+path)
    require(all(current.get(path)==value for path,value in base.items()),
            "An existing main file was modified in the first-pass additive stage")
    print("EXACT_ADDITIVE_MIGRATION_VERIFIED",len(staged),"DEFERRED_SECOND_PASS",len(deferred))
    print("SOURCE_STAGING_ONLY_NO_LEAN_PROOF_ACCEPTANCE")
if __name__=="__main__":
    main()
