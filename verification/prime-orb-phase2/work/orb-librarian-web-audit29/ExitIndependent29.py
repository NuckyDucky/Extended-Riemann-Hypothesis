"""Read-only pinned comparison. Run with Python 3.10+, redirect stdout for JSON."""
from pathlib import Path
from hashlib import sha256
import csv, json, zlib, heapq, itertools
from collections import Counter
from array import array

base = Path(__file__).resolve().parent
pin = json.loads((base/'Web.pin.json').read_bytes())
data = (base/'Web.edges.z').read_bytes()
assert sha256(data).hexdigest() == pin['sha256']
raw = zlib.decompress(data)
assert sha256(raw).hexdigest() == pin['raw_sha256'] == '361073476af224554c5e60325bea9a30e1b8e957d2cdb59d2a98bb8878546865'
table = (base.parent/'orb-phase2-29/schedules/alternate/Suppliers.tsv').read_bytes()
pub = {r['name']:r['module'] for r in csv.DictReader(table.decode('utf-8-sig').splitlines(), delimiter='\t') if r['published']=='1'}
name, owner, adj = [], [], []
for line in raw.splitlines():
    n,kind,mod,deps = line.decode().split('\t')
    name.append(n)
    owner.append(mod)
    adj.append(array('I',map(int,deps.split(','))) if deps else array('I'))
del raw
assert len(name)==len(set(name))==pin['stats']['nodes']
assert sum(map(len,adj))==pin['stats']['edges']
assert all(max(row,default=0)<len(name) for row in adj)
stop={i for i,n in enumerate(name) if n in pub}
result=dict(graph=pin['raw_sha256'],table=sha256(table).hexdigest(),published=len(pub),present=len(stop),owner_changes=sorted(name[i] for i in stop if owner[i]!=pub[name[i]]),roots={},comparisons={})
roots=['PrimeOrb.HardWeb.control','PrimeOrb.Barrier.fixed_price','PrimeOrb.Direct.pair_by_energy']
sets={}
for root in roots:
    start=name.index(root)
    seen=set()
    stack=[start]
    while stack:
        u=stack.pop()
        if u in seen: continue
        seen.add(u)
        stack.extend(v for v in adj[u] if v not in seen)
    dist={}
    heap=[(0,start)]
    exits=set()
    offered={start}
    while heap:
        d,u=heapq.heappop(heap)
        dist[u]=d
        for v in adj[u]:
            if v in stop: exits.add((u,v))
            elif v not in offered:
                offered.add(v)
                heapq.heappush(heap,(d+1,v))
    sources={u for u,v in exits}
    targets={v for u,v in exits}
    assert targets <= seen & stop and set(dist)<=seen-stop
    sets[root]=dict(edges=exits,sources=sources,targets=targets,full=seen&stop)
    result['roots'][root]=dict(reachable=len(seen),full_edges=sum(len(adj[u]) for u in seen),prefix=len(dist),full=len(seen&stop),edges=len(exits),sources=len(sources),targets=len(targets),distances={name[u]:dist[u] for u in sources},exit_edges=sorted([name[u],name[v]] for u,v in exits))
for a,b in itertools.combinations(roots,2):
    c=result['comparisons'][a+' vs '+b]={}
    for k,A in sets[a].items():
        B=sets[b][k]
        show=lambda x: [name[i] for i in x] if k=='edges' else name[x]
        c[k]=dict(common=len(A&B),only_left=sorted(map(show,A-B)),only_right=sorted(map(show,B-A)))
print(json.dumps(result,sort_keys=True,indent=2))
