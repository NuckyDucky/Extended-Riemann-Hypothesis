"""First entries into the published supplier list from one saved Lean graph. No new Lean invocation."""
from array import array
from collections import deque
import time
start=time.perf_counter()
import sys, json, csv, zlib, hashlib
from pathlib import Path
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d))
from WebIndependent import Graph,names_hash,digest,check,Counter
j=json.loads((d/'Web.pin.json').read_bytes())
g=Graph(d/'Web.edges.z',j)
pub=d.parent/'orb-phase2-29/schedules/alternate/Suppliers.tsv'
with pub.open(encoding='utf-8-sig') as f:
 slots={r['name']:r['module'] for r in csv.DictReader(f,delimiter='\t') if r['published']=='1'}
control='PrimeOrb.HardWeb.control'
barrier='PrimeOrb.Barrier.fixed_price'
old='PrimeOrb.Direct.pair_by_energy'

def front(g,root,stops):
    order=[g.index[root]]
    parent={order[0]:None}
    edges=[]
    steps=set(g.index[s] for s in stops)
    for i in order:
        for k in g.adj[i]:
            if k in steps:
                edges.append((g.name[i],g.name[k]))
            elif k not in parent:
                parent[k]=i
                order.append(k)
    return parent,edges

import subprocess
independent=json.loads(subprocess.check_output([sys.executable,'-B',str(d/'ExitIndependent29.py')]))
check(j['raw_sha256']=='361073476af224554c5e60325bea9a30e1b8e957d2cdb59d2a98bb8878546865','wrong graph')
audit=json.loads((d/'WebAudit.json').read_bytes())
check(digest(pub.read_bytes())==audit['slots_reference'],'supplier list')
check(len(slots)==3849 and all(g.owner.get(n)==o for n,o in slots.items()),'owner mismatch')
roots={'web':control,'barrier':barrier,'old':old}
def path(parent,n):
    route=[]
    i=g.index[n]
    while i is not None:
        route.append(g.name[i])
        i=parent[i]
    return route[::-1]
def tab(name,header,rows):
    with (d/(name+'.tsv')).open('w',encoding='utf-8',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(header.split())
        w.writerows(rows)
def family(n):
    return 'Tensor' if g.owner[n].startswith('OAI.NumberTheory.Transcendence.Tensor.') else 'project'
def route(xs):return ' → '.join(xs)
starts,boundaries,closures,whole,details={},{},{},{},{}
for key,root in roots.items():
    p,edges=front(g,root,slots)
    full,_=front(g,root,())
    hits={g.name[i] for i in full}
    check(hits==g.closure(root),root)
    check(len(edges)==len(set(edges)),root)
    check({g.name[i] for i in p}.isdisjoint(slots),root)
    e=set(edges)
    targets={n for _,n in e}
    sources={s for s,_ in e}
    starts[key]=p
    boundaries[key]=e
    whole[key]=full
    closures[key]=hits.intersection(slots)

    details[key]=dict(root=root,full=len(full),full_sha256=names_hash(hits),non_slot_reachable=len(p),
        reachable_slots=len(closures[key]),slot_sha256=names_hash(closures[key]),
        first_edges=len(e),sources=len(sources),first_targets=len(targets),
        edge_owners=dict(Counter(g.owner[s] for s,t in e)),first_source_family=dict(Counter(family(s) for s,t in e)),
        reentry_edges=sum(1 for s in hits-set(slots) if g.index[s] not in p for x in g.adj[g.index[s]] if g.name[x] in slots))
    witness=independent['roots'][root]
    check(witness['reachable']==len(hits) and witness['prefix']==len(p) and witness['full']==len(closures[key]),root)
    check(sorted([a,b] for a,b in e)==witness['exit_edges'],root)
    check({n:len(path(p,n))-1 for n in sources}==witness['distances'],root)
    if root in audit['closures']:
        check(details[key]['full_sha256']==audit['closures'][root]['full_set_sha256'],root)
    print(key,len(hits),len(p),len(e),len(targets),details[key]['first_source_family'])
check(closures['web']==closures['barrier'] and len(closures['web'])==3833,'matching reference')
check(closures['old']==set(slots),'old reference')
difference=sorted(closures['old']-closures['web'])
check(difference==independent['comparisons'][control+' vs '+old]['full']['only_right'],'16 changes')
all_edges=set.union(*boundaries.values())

rows=[]
def report(k,e):
    s,t=e
    if e not in boundaries[k]:return ('','')
    p=path(starts[k],s)+[t]
    check(p[0]==roots[k] and all(a not in slots and g.index[b] in g.adj[g.index[a]] for a,b in zip(p,p[1:])),e)
    return (len(p)-1,route(p))
for s,t in sorted(all_edges):
    e=(s,t)
    rows.append([s,t,g.owner[s],g.owner[t],g.kind[s],g.kind[t],family(s),
        '+'.join(k for k in roots if e in boundaries[k]),*[field for k in roots for field in report(k,e)]])
hdr='caller supplier caller_owner supplier_owner caller_kind supplier_kind family present web_length web_path barrier_length barrier_path old_length old_path'
tab('FirstExits29',hdr,rows)
tab('ChangedExits29',hdr,[r for r in rows if bool(r[8])!=bool(r[10])])
tab('OldOnly16', 'name owner kind first_supplier old_length old_path', [
    (n,g.owner[n],g.kind[n],next(s for s in path(whole['old'],n) if s in slots),len(path(whole['old'],n))-1,route(path(whole['old'],n))) for n in difference])
entries={k:Counter(t for _,t in e) for k,e in boundaries.items()}
tab('SlotPaths29','name owner kind web_entry_edges barrier_entry_edges old_entry_edges web_path barrier_path old_path',[
    (n,g.owner[n],g.kind[n],*(entries[k][n] for k in roots),
     *(route(path(whole[k],n)) if n in closures[k] else '' for k in roots)) for n in sorted(slots)])

names=['FirstExits29','ChangedExits29','OldOnly16','SlotPaths29']
out=dict(graph=j['raw_sha256'],reference=audit['slots_reference'],roots=details,
    method="First slot on each path. Combined statement and proof dependencies. No resident stops. Shortest non-slot prefix per edge. Length in edges. Independent heap and DFS validation.",
    shared_edges=len(boundaries['web']&boundaries['barrier']),web_only=len(boundaries['web']-boundaries['barrier']),
    barrier_only=len(boundaries['barrier']-boundaries['web']),old_only=difference,
    files={n+'.tsv':digest((d/(n+'.tsv')).read_bytes()) for n in names},seconds=round(time.perf_counter()-start,3))
(d/'ExitSummary29.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print(out['shared_edges'],out['web_only'],out['barrier_only'],len(difference),out['seconds'])
