from pathlib import Path
import json,csv,collections,os,hashlib,sys
from collections import Counter,defaultdict,deque
w=Path(__file__).resolve().parent.parent/"orb-arithmetic27"
rr=w.parent/'orb-reinforce28'/'supported'
base=w.parent/"lean-research-engine"
def rows(file):
 with file.open(encoding='utf-8-sig') as fp:
  return [line.rstrip('\r\n').split('\t') for line in fp]
source=rows(rr/'modules.tsv')
own={m for m,local,size in source if local=='true'}
graph=rows(rr/'graph.tsv')
owner={n:m for m,n,*_ in graph}
thm={n for m,n,t,*_ in graph if t=='true'}
idx={r[1]:i for i,r in enumerate(graph)}
def kid(n):
 return tuple(graph[int(i)][1] for i in graph[idx[n]][4].split(',') if i)
def walk(root,children):
 parents={root:None};q=deque([root])
 while q:
  node=q.popleft()
  for t in children(node):
   if t in parents:continue
   parents[t]=node;q.append(t)
 return parents
def route(parents,n):
 path=[]
 while n is not None:path.append(n);n=parents[n]
 return path[::-1]

import sqlite3,types,zlib
sys.path.insert(0,str(base.resolve()))
from engine import project,audit_graph
db=sqlite3.connect((base.resolve()/'.data/research.db').as_uri()+'?mode=ro',uri=True)
db.execute('PRAGMA query_only=ON')
db.execute('PRAGMA cache_size=-2048')
db.execute('begin')
raw=db.execute("select rev,meta,root from snapshot where label='live437'").fetchone()
rev,meta,folder=raw[0],json.loads(raw[1]),raw[2]
record={'label':'live437','meta':meta,'rev':rev,'path':str((w/'HorizonSharp.lean').resolve()),'status':'loaded','root':folder}
engine=types.SimpleNamespace(db=db,_project_graph_cache={})
live=audit_graph.live_overlay(engine,record)
rec,idL,ownL=project._load(engine,record,live)
ol={n:m for m,n,sk,d in rec}
def kidL(n):return tuple(rec[i][1] for i in rec[idL[n]][3])

# The released engine's public count of "reached" excludes the root.
# Compare edges on the loaded snapshot, never using it to assert kernel replay.
def report():
 lines=['root\tproject_including_root\treached_without_root\tname_differences\tedge_differences']
 for r in ('ByOrbit.statement','ByFirst.statement','ByDigits.statement','Sharp.FromChannel.chebotarev'):
    n='OrbArithmetic.'+r
    info=json.loads((rr.parent/'engine'/(r+'.project.json')).read_text(encoding='utf-8-sig'))
    if not info['project_complete'] or info['revision']!=rev:raise ValueError('wrong live snapshot')
    x=set(walk(n,kid))
    y=set(walk(n,kidL))
    drift=sum(len(set(kid(k))^set(kidL(k))) for k in x&y)
    if x!=y or drift or len(x)!=info['project_declarations'] or len(x)-1!=info['reached']:
        raise ValueError('root mismatch',r,x-y,y-x,drift)
    lines.append(f'{n}\t{len(x)}\t{len(x)-1}\t{len(x^y)}\t{drift}')
 print('Snapshot',rev)
 print('\n'.join(lines))
 db.rollback();db.close()
if __name__=='__main__':report()
