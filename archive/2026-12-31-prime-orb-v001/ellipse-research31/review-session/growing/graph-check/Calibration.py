"""Independent frozen graph checker. Standard Python with assertions, no engine calls."""
import hashlib, json, zlib
from pathlib import Path
from collections import Counter, defaultdict

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
home = Path(__file__).resolve().parent
matrix = home.parents[2]/"matrix"
prefix = "SuperZeta.UnitGrid31."
expected = {
    "cal-sequence":prefix+"uncalibrated_sequence",
    "cal-erasure":prefix+"erased_iff",
    "radial-node":"SuperZeta.Radial31.decode_node",
    "radial-continuous":"SuperZeta.Radial31.decode_continuous",
    "measurement-sequence":prefix+"direct_sequence",
    "measurement-affine":prefix+"affine_recovery",
    "measurement-single":prefix+"unlabelled",
}
std = {"propext","Classical.choice","Quot.sound"}
load = lambda p:json.loads(Path(p).read_text(encoding="utf-8-sig"))
sha = lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()

def collect():
    groups = defaultdict(list)
    for tag in expected:
        wf,af = [matrix/(tag+"-"+s+".json") for s in ("workflow","audit")]
        w,a = load(wf),load(af)
        e=w["evidence"]
        assert a["name"]==expected[tag]
        assert a["name"]==w["name"] and a["id"]==w["selection"]["id"]
        assert w["state"]=="complete" and w["receipt"]["state"]=="matched"
        assert w["loaded"]["matched"] and w["graph"]["state"]=="ready"
        assert a["project"]==w["project"] and a["label"]==w["loaded"]["label"]
        assert a["revision"]==w["loaded"]["revision"]==w["graph"]["revision"]
        assert a["graph_sha256"]==w["graph"]["sha256"]==sha(e["graph"])
        assert a["scope"]=="full" and a["graph_source"]=="frozen_direct_full"
        assert a["status"]=="loaded" and a["graph_complete"] and not a["truncated"]
        assert a["missing_count"]==a["boundary_count"]==0 and not a["forbidden_hits"]
        assert a["graph_axiom_policy"]==a["axiom_policy"]=="pass" and not a["disallowed"]
        assert set(a["axioms"])==set(a["graph_axioms"])==std
        assert sha(e["receipt"])==w["receipt"]["sha256"] and load(e["capture"])==load(e["receipt"])
        m = load(e["loaded_manifest"])
        assert m["revision"]==a["revision"] and m["toolchain"]=="4.37.0"
        mod=w["module"]
        assert sha(e["source"])==m["source"][mod+".lean"]==w["source_sha256"]==load(e["receipt"])["sha256"]
        assert m["lib"][mod+".olean"]==load(e["receipt"])["parts"][mod+".olean"]
        groups[a["graph_sha256"]].append((tag,w,a))
    return groups

def traverse(adj,seeds):
    seen=set()
    order=[]
    for s in seeds:
        if s in seen: continue
        pending=[(s,iter(adj[s]))]
        seen.add(s)
        while pending:
            i,it=pending[-1]
            j=next(it,None)
            if j is None:
                order.append(i)
                pending.pop()
            elif j not in seen:
                seen.add(j)
                pending.append((j,iter(adj[j])))
    return order

def cycles(adj):
    # Kosaraju on the whole pinned graph. A closure is a union of components.
    rev=[[] for _ in adj]
    for i,edges in enumerate(adj):
        for j in edges:
            assert 0<=j<len(adj)
            rev[j].append(i)
    assigned=set()
    cyclic=[]
    for i in reversed(traverse(adj,range(len(adj)))):
        if i in assigned: continue
        block={i}
        stack=[i]
        assigned.add(i)
        while stack:
            for j in rev[stack.pop()]:
                if j not in assigned:
                    block.add(j)
                    assigned.add(j)
                    stack.append(j)
        if len(block)>1 or i in adj[i]:
            cyclic.append(block)
    assert len(assigned)==len(adj)
    return cyclic

def group(digest,rows):
    w0=rows[0][1]
    print("GRAPH", w0["project"],w0["loaded"]["revision"],digest)
    packed=Path(w0["evidence"]["graph"]).read_bytes()
    assert hashlib.sha256(packed).hexdigest()==digest
    table=[s.split("\t") for s in zlib.decompress(packed).decode().split("\n") if s]
    idx={row[0]:i for i,row in enumerate(table)}
    assert len(idx)==len(table)
    adj=[tuple(map(int,row[3].split(","))) if row[3] else () for row in table]
    blocks=cycles(adj)
    def inspect(name,kind="theorem"):
        i=idx[name]
        assert table[i][1]==kind
        closure=set(traverse(adj,[i]))
        names={table[j][0] for j in closure}
        assert {table[j][0] for j in closure if table[j][1]=="axiom"}==std
        assert not names.intersection({"sorryAx","Lean.trustCompiler","Lean.ofReduceBool"})
        hit=[b for b in blocks if b.intersection(closure)]
        assert all(b<=closure for b in hit)
        counts=Counter(table[j][1] for b in hit for j in b)
        assert not set(counts)-{"constructor","inductive"},counts
        print(name,"dependencies",len(names)-1,"cycles",len(hit),"inductives",counts["inductive"],
              "constructors",counts["constructor"],"standard axioms")
        return names
    for tag,w,a in rows:
        name=a["name"]
        reached=inspect(name)
        assert len(reached)-1==a["reached"]
        assert table[idx[name]][2]==w["module"] and len(adj[idx[name]])==a["direct_count"]
        check=a["target_paths"]
        assert not check["traversal_truncated"]
        targets=check["targets"]
        assert len(targets)==check["target_count"]
        req={t for t,v in targets.items() if v["required"]}
        ban={t for t,v in targets.items() if v["forbidden"]}
        assert req==set(a["required_hits"])==set(a["required_paths"])
        assert req<=reached and ban.isdisjoint(reached)
        def path(t,p):
            assert p[0]==name and p[-1]==t
            assert all(idx[y] in adj[idx[x]] for x,y in zip(p,p[1:]))
        for t,p in a["required_paths"].items(): path(t,p)
        for t,v in targets.items():
            assert v["in_graph"]==(t in idx) and v["reachable"]==(t in reached)
            parents = {s for s in reached if idx[t] in adj[idx[s]]} if t in reached else set()
            assert len(parents)==v["incoming_count"]
            assert {e["parent"] for e in v["incoming"]}<=parents
            if v["output_truncated"]:
                print("Clipped incoming display restored",t,sorted(parents))
            for e in v["incoming"]: path(t,e["path"])
        for side in ("type","value_only"):
            for t,p in a["consumer_paths"][side]["required_paths"].items(): path(t,p)
        print(tag,"required",len(req),"forbidden",len(ban),"forbidden names absent from graph",
              len(ban-set(idx)),"paths agree")
        if tag.startswith("measurement-"):
            assert {prefix+"through",prefix+"data",prefix+"Sole",
                    "SuperZeta.Reference.entireCorrection","SuperZeta.QuartetShiftContinuation.upper",
                    "SuperZeta.UnitSpectrum.levelHeight"}<=reached
            print("Correctness proof reaches through, data, entireCorrection, Sole, upper and levelHeight")
    if not any(t=="measurement-single" for t,w,a in rows): return
    avoid={prefix+s for s in ["through","data","site","amplitude","G","H","Sole","Annulus","decode"]}
    avoid.update({"SuperZeta.MellinFilter31.node","SuperZeta.MellinFilter31.sample",
                  "SuperZeta.QuartetShiftContinuation.upper","SuperZeta.UnitSpectrum.levelHeight",
                  "SuperZeta.MellinRootPeeling.mode","SuperZeta.Reference.entireCorrection"})
    print("Indexed or model names present in pinned graph",sorted(avoid.intersection(idx)))
    must={"SuperZeta.Radial31.decode","SuperZeta.Radial31.recoverHeight","SuperZeta.Radial31.poleRadius",
          "SuperZeta.RootBounds.u", "SuperZeta.RootBounds.x", "Function.invFunOn","Real.circleAverage"}
    must.update(prefix+s for s in ["measuredRoot","responseAt","jump","delayed"])
    for name in ("measuredRoot","measuredGain","estimatedFilter"):
        if name=="measuredGain":
            must.update({prefix+name,"SuperZeta.QuartetShiftContinuation.quarter"})
        if name=="estimatedFilter":
            must.update({prefix+name,prefix+"fitLine"})
        seen=inspect(prefix+name,"def")
        assert not avoid.intersection(seen),sorted(avoid.intersection(seen))
        assert must<=seen,sorted(must-seen)
        print("All reached project symbols",json.dumps(sorted(s for s in seen if s.startswith(("SuperZeta.","E31.")))))
        print("Uses circleAverage, responseAt, invFunOn and continuous parametrization. No indexed or model name reached.")
groups=collect()
for digest,rows in groups.items(): group(digest,rows)
print("PASS",sum(len(rows) for rows in groups.values()),"paired audits and workflows, plus three estimator definitions. No kernel replay.")

