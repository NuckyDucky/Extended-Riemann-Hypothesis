from pathlib import Path
import sys,json,zlib,hashlib
from collections import Counter
from array import array
p=Path(__file__).resolve().parent/'evidence'
a=json.loads((p/'Closure.json').read_bytes())
h=a['graph']
data=(p/'Dependencies.tsv.z').read_bytes()
assert hashlib.sha256(data).hexdigest()==h
raw=zlib.decompress(data)
assert hashlib.sha256(raw).hexdigest()==a['graph_raw']
names=[];kind=[];adj=[]
for row in raw.split(b'\n')[:-1]:
 n,k,m,e=row.split(b'\t')
 names.append(n.decode());kind.append(k.decode())
 adj.append(array('I',map(int,e.split(b','))) if e else ())
assert len(names)==a['graph_stats']['nodes'] and sum(map(len,adj))==a['graph_stats']['edges']
sys.setrecursionlimit(20000)
rank=[-1]*len(names);low=[0]*len(names);active=set();stack=[];cycles=[];i=0
def dfs(v):
 global i
 rank[v]=low[v]=i;i+=1;active.add(v);stack.append(v)
 for w in adj[v]:
  if rank[w]<0:
   dfs(w);low[v]=min(low[v],low[w])
  elif w in active:low[v]=min(low[v],rank[w])
 if rank[v]==low[v]:
  group=[]
  while True:
   w=stack.pop();active.remove(w);group.append(w)
   if w==v:break
  if len(group)>1 or v in adj[v]:
   cycles.append({names[x]:kind[x] for x in group})
for v in range(len(names)):
 if rank[v]<0:dfs(v)

if not __debug__:
    raise RuntimeError('Run the audit with assertions enabled')
assert cycles == json.loads((p/'Cycles.json').read_bytes())['components']
assert not any('theorem' in c.values() for c in cycles)
assert len(set(names))==len(names)
assert {n for n,k in zip(names,kind) if k=='axiom'} == {'propext','Quot.sound','Classical.choice'}
assert not set(names).intersection({'sorryAx','FieldTarget.OrbMatrixInput.matrix_obstruction','OrbArithmetic.price_pair'})
owners=[row.split(b'\t')[2].decode() for row in raw.split(b'\n')[:-1]]
assert all(owners) and not any(m.startswith('OAI.NumberTheory.Transcendence.Tensor.') for m in owners)
seeds=[i for i,m in enumerate(owners) if m=='PaperComplete']
assert len(seeds)==a['local_constants']==a['graph_stats']['seeds']
id_by_name=dict(zip(names,range(len(names))))
def reachable(roots):
    todo=list(roots)
    seen=set(todo)
    for i in todo:
        for j in adj[i]:
            if j not in seen:
                todo.append(j)
                seen.add(j)
    return seen
assert len(reachable(seeds))==len(names)
theorems=[i for i in seeds if kind[i]=='theorem']
assert len(theorems)==a['all_local_theorems']
assert len(reachable(theorems))==a['theorem_closure']['nodes']
for name,r in a['roots'].items():
    if name in a['separate_suppliers']:
        assert r['graph_complete'] and not r['truncated'] and r['missing_count']==0
        continue
    assert len(reachable([id_by_name[name]]))==r['nodes'],name
for name,r in json.loads((p/'RootPaths.json').read_bytes()).items():
    for supplier,path in r['required_paths'].items():
        assert path[0]==name and path[-1]==supplier
        for x,y in zip(path,path[1:]):
            assert id_by_name[y] in adj[id_by_name[x]],(x,y)
print('Verified recorded graph',len(names),'declarations',sum(map(len,adj)),'edges',len(cycles),'cyclic components, none containing a theorem')
