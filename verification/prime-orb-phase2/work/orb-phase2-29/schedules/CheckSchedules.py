"""Read the engine's locally loaded closure and the public name lists. No builds."""
import csv
import hashlib
import json
from pathlib import Path
import zlib

HERE = Path(__file__).resolve().parent
workflow = json.loads((HERE / "WorkflowGrids.log").read_text(encoding="utf-8"))
audit = json.loads((HERE / "GridsAudit.json").read_text(encoding="utf-8"))
assert workflow["safe_to_start_audit"] and workflow["graph"]["sha256"] == audit["graph_sha256"]
assert workflow["graph"]["revision"] == audit["revision"] and audit["graph_complete"]
raw = Path(workflow["evidence"]["graph"]).read_bytes()
body = zlib.decompress(raw)
assert workflow["graph"]["sha256"] in (hashlib.sha256(raw).hexdigest(),hashlib.sha256(body).hexdigest())
rows = [x.split("\t") for x in body.decode().splitlines()]
ids = {x[0]:i for i,x in enumerate(rows)}
assert len(rows) == len(ids)
def follow(root):
    todo, seen = [ids[root]], set()
    while todo:
        x = todo.pop()
        if x not in seen:
            seen.add(x)
            todo.extend(int(y) for y in rows[x][3].split(",") if y)
    return {rows[i][0] for i in seen}

prefix = "OAI.NumberTheory.Transcendence.Tensor."
epics = {prefix + "Diagonal." + r[1] for r in csv.reader((HERE/"outside.tsv").read_text(encoding="utf-8").splitlines(), delimiter="\t")}
assert len(epics) == 55
publication = HERE.parents[1]/"prime-orb-release28/docs/preprints/2026-12-28"
import sys
sys.path.insert(0,str(publication))
import CheckRetained as public
g=public.load(True)
old=g.names(g.visit([public.r.SLOTS]) & g.tensor)
assert len(old) == 3849
print("Prior public slot owner count",len(old))
for root in ("packing","density","pair"):
    names = follow("PrimeOrb.Schedules." + root)
    if root == "pair":
        assert len(names) == audit["reached"] + 1
    local = {x for x in names if rows[ids[x]][2].startswith(prefix)}
    print(root, "loaded",len(names),"local Tensor owners",len(local),
          "match public slot names",len(names & old),"of",len(old),
          "outside Epics",len(names & epics),"of",len(epics))
    if root == "packing":
        print("Public slot names missing locally:", sorted(old - names)[:20])
        print("Additional names with local Tensor owners:", sorted(local - old)[:20])
        print("Surviving outside Epics by direct references")
        for x in sorted(epics & names):
            callers = sorted(y for y in names if str(ids[x]) in rows[ids[y]][3].split(','))
            print(x.removeprefix(prefix+"Diagonal."), len(callers), [y.removeprefix(prefix+"Diagonal.") for y in callers])
