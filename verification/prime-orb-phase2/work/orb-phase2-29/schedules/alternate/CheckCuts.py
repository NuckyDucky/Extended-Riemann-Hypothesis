"""Compare two checked price closures against the published slot supplier names."""
import csv, hashlib, json, sys, zlib
from pathlib import Path
HERE = Path(__file__).resolve().parent
publication = HERE.parents[2]/"prime-orb-release28/docs/preprints/2026-12-28"
sys.path.insert(0,str(publication))
import CheckRetained as public

def read(module):
    cwd = HERE.parent if module == "Grids" else HERE
    workflow = json.loads((cwd / f"Workflow{module}.log").read_text(encoding="utf-8"))
    audit = json.loads((cwd / f"{module}Audit.json").read_text(encoding="utf-8"))
    assert workflow["safe_to_start_audit"] and workflow["graph"]["sha256"] == audit["graph_sha256"]
    assert workflow["graph"]["revision"] == audit["revision"] and audit["graph_complete"]
    assert audit["missing_count"] == 0
    assert hashlib.sha256((cwd / f"{module}.lean").read_bytes()).hexdigest() == workflow["source_sha256"]
    raw = Path(workflow["evidence"]["graph"]).read_bytes()
    body = zlib.decompress(raw)
    assert workflow["graph"]["sha256"] in (hashlib.sha256(raw).hexdigest(), hashlib.sha256(body).hexdigest())
    rows = [x.split("\t") for x in body.decode().splitlines()]
    ids = {x[0]:i for i,x in enumerate(rows)}
    assert len(ids) == len(rows)
    def follow(root):
        todo, seen = [ids[root]], set()
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo.extend(int(y) for y in rows[x][3].split(",") if y)
        return {rows[i][0] for i in seen}
    return audit, workflow, rows, ids, follow

prefix = "OAI.NumberTheory.Transcendence.Tensor."
ns = "PrimeOrb.Barrier."
epics = {prefix + "Diagonal." + r[1] for r in csv.reader((HERE.parent/"outside.tsv").read_text(encoding="utf-8").splitlines(), delimiter="\t")}
assert len(epics)==55
g = public.load(True)
old = g.names(g.visit([public.r.SLOTS]) & g.tensor)
assert len(old) == 3849
print("Published Tensor declarations at Slots.windows",len(old))
a, wf, rows, ids, follow = read("Cold")
names = {}
for f in [ns+"choice", ns+"barrier", ns+"conditional_price", ns+"locate", ns+"repaired",ns+"price"]:
    closure = follow(f)
    names[f] = closure
    local = {x for x in closure if rows[ids[x]][2].startswith(prefix)}
    print(f, "closure including root",len(closure),"local Tensor owners",len(local),
          "published slot names",len(old & closure),"of",len(old),
          "outside Epics",len(closure & epics),"of",len(epics))
    if f == ns+"price": assert len(closure) == a["reached"]+1
wa = json.loads((HERE/"WorkflowBarrier.log").read_text(encoding="utf-8"))
ba = json.loads((HERE/"BarrierAudit.json").read_text(encoding="utf-8"))
assert wa["safe_to_start_audit"] and wa["graph"]["sha256"] == ba["graph_sha256"]
assert wa["graph"]["revision"] == ba["revision"] and ba["graph_complete"] and not ba["missing_count"]
assert hashlib.sha256((HERE/"Barrier.lean").read_bytes()).hexdigest() == wa["source_sha256"]
assert len(names[ns+"conditional_price"]) == ba["reached"]+1
conditional, closed = names[ns+"conditional_price"], names[ns+"price"]
ag, _, rowsg, idsg, followg = read("Grids")
grids = followg("PrimeOrb.Schedules.pair")
assert len(grids) == ag["reached"]+1
localold = followg("PrimeOrb.Schedules.packing")
assert not (old-localold)
def owner(x):
    if x in ids:
        return rows[ids[x]][2]
    elif x in idsg:
        return rowsg[idsg[x]][2]
    return ""
print("Earlier pair local Tensor owners", len([x for x in grids if owner(x).startswith(prefix)]))
print("Earlier packing local Tensor owners", len([x for x in localold if owner(x).startswith(prefix)]))
with (HERE/"Suppliers.tsv").open("w",encoding="utf-8", newline="") as out:
    w = csv.writer(out,delimiter="\t")
    w.writerow(["name","module","published","local_packing","conditional_price","closed_price","outside_epic"])
    for x in sorted(old | {z for z in (closed | conditional | localold) if owner(z).startswith(prefix)}):
        w.writerow([x, owner(x),*(int(x in ref) for ref in [old,localold,conditional,closed,epics])])
for label, result in [("conditional",conditional),("closed",closed)]:
    print(label,"absent published slots",len(old-result))
    print(label,"absent outside Epics",sorted(z.removeprefix(prefix+"Diagonal.") for z in epics-result))
    if len(old-result) < 100:
        print(label,"absent names",sorted(z.removeprefix(prefix+"Diagonal.") for z in old-result))
print("Restored in full supplier",len((closed-conditional)&old))
print("Local Tensor names added relative to Grids at full price",
      len([x for x in closed-grids if owner(x).startswith(prefix)]))
print("Tensor names in Grids absent from full price",
      len([x for x in grids-closed if owner(x).startswith(prefix)]))
if (HERE/"FixedAudit.json").exists():
    import gc
    names.clear()
    del follow, rows, ids, rowsg, idsg, followg
    gc.collect()
    af, wf, rows, ids, follow = read("Fixed")
    ac = json.loads((HERE/"ConstantsAudit.json").read_text(encoding="utf-8"))
    wc = json.loads((HERE/"WorkflowConstants.log").read_text(encoding="utf-8"))
    assert wc["safe_to_start_audit"] and wc["graph"]["sha256"] == ac["graph_sha256"]
    assert wf["graph"]["sha256"] == ac["graph_sha256"] and ac["graph_complete"] and not ac["missing_count"]
    assert wf["graph"]["revision"] == ac["revision"]
    bare = follow(ns+"failure")
    fixed = follow(ns+"fixed_price")
    constants = follow(ns+"constants")
    assert len(fixed) == af["reached"]+1 and len(constants) == ac["reached"]+1
    for name, lst in [("failure",bare),("fixed_price",fixed),("constants",constants)]:
        local = {x for x in lst if rows[ids[x]][2].startswith(prefix)}
        print("Final",name,"closure including root",len(lst),"local Tensor owners",len(local),
              "published slot names",len(old & lst),"of",len(old),
              "outside Epics",len(lst & epics),"of",len(epics))
    ag, _, rowsg, idsg, followg = read("Grids")
    for tag, control, result in [("price",grids,fixed),("failure",localold,bare)]:
        diff = {}
        for label, missing in [("removed",control-result),("added",result-control)]:
            diff[label] = {x for x in missing if owner(x).startswith(prefix)}
            print("Final",tag,label,"Tensor",len(diff[label]))
            print("Final",tag,label,"all",len(missing))
        print("Final",tag,"published slots absent",len(old-result))
        with (HERE/("Delta-"+tag+".tsv")).open("w",encoding="utf-8",newline="") as out:
            w = csv.writer(out,delimiter="\t")
            w.writerow(["direction","name","owner","in_published_slots"])
            for label, group in diff.items():
                for x in sorted(group):
                    w.writerow([label,x,owner(x),int(x in old)])
