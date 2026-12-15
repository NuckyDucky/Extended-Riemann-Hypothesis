"""Validate the ERH declaration graph, retain ALL edges, and generate smaller views.
Uses the exact trace row format and sorted (name, owner) digest used by the repository.
"""
from __future__ import annotations
from collections import Counter, deque
import argparse, csv, gzip, hashlib, json
from pathlib import Path

ROOT = 'FieldTarget.FiniteGrid.supplied_erh'
AXIOMS = ['Classical.choice', 'Quot.sound', 'propext']
DIGEST = 'a14b1ac0dd0eff41a08b38a272aad9816d945a23e2f72817041a586d2c05a33f'
WATCH = [
    'FieldTarget.FiniteGrid.conclusion', 'FieldTarget.FiniteGrid.supplied_line',
    'FieldTarget.FiniteGrid.two_limits', 'FieldTarget.FiniteGrid.convergence',
    'FieldTarget.Recovery.matrix_obstruction', 'FieldTarget.Recovery.control_of_matrix',
    'FieldTarget.Recovery.Joint.factor', 'FieldTarget.RecoveryPrice.transfer',
    'FieldTarget.Recovery.lift_of_exact', 'FieldTarget.Recovery.root_clear',
    'FieldTarget.PrimePairs.AxisSparse.meet',
    'OAI.NumberTheory.Transcendence.Grid.vander_mul_lagrange_of_le',
]

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def write_json(path, x):
    path.write_text(json.dumps(x, ensure_ascii=False, indent=2)+'\n', encoding='utf8')

def summarize(src, out, strict=True):
    with src.open(encoding='utf-8-sig') as f:
        axioms = sorted(json.loads(next(f)))
        loaded = set(json.loads(next(f)))
        rows = [json.loads(line) for line in f if line.strip()]
    require(rows and rows[0][:3] == [ROOT, 'FiniteGridERH', 'theorem'], 'Wrong root or kind')
    names, owners, kinds, edges, bodies = zip(*rows)
    N=len(names)
    require(len(set(names)) == N, 'Duplicate declaration name')
    require(set(owners) <= loaded, 'Unloaded owner module')
    require(axioms == AXIOMS == sorted(n for n,k in zip(names,kinds) if k=='axiom'), 'Axiom audit failed')
    for i,(e,b) in enumerate(zip(edges,bodies)):
        require(all(type(j) is int and 0 <= j < N for j in e+b), f'Invalid edge: {i}')
        require(len(e)==len(set(e)) and len(b)==len(set(b)), f'Duplicate edge: {i}')
        require(set(b)<=set(e) and (kinds[i]=='theorem' or not b), f'Invalid theorem-body edge: {i}')
    parent={0:None}; q=deque([0]); body_parent={0:None}; qb=deque([0])
    for adj,pending,parents in ((edges,q,parent),(bodies,qb,body_parent)):
        while pending:
            i=pending.popleft()
            for j in adj[i]:
                if j not in parents:
                    parents[j]=i; pending.append(j)
    require(len(parent)==N, 'Not all declarations are root-reachable')
    h=hashlib.sha256()
    for pair in sorted(zip(names,owners)):
        h.update((json.dumps(pair,ensure_ascii=False,separators=(',',':'))+'\n').encode('utf8'))
    closure_digest=h.hexdigest()
    module_counts=Counter(owners)
    if strict:
        require(N==164731 and len(module_counts)==5491, 'Unexpected closure counts')
        require(closure_digest==DIGEST, 'Published name/owner digest did not match')
    module_edges=Counter(); body_module_edges=Counter()
    for i,e in enumerate(edges):
        module_edges.update((owners[i],owners[j]) for j in e if owners[i]!=owners[j])
        body_module_edges.update((owners[i],owners[j]) for j in bodies[i] if owners[i]!=owners[j])
    idx={n:i for i,n in enumerate(names)}
    paths={}; focus={0}; focused_edges=set()
    # Use actual proof-body paths where available, never synthesize a dependency.
    for name in WATCH:
        if name not in idx: continue
        j=idx[name]; parents=body_parent if j in body_parent else parent
        path=[]
        while j is not None:
            path.append(j); j=parents[j]
        path.reverse(); focus.update(path); focused_edges.update(zip(path,path[1:]))
        paths[name]={'kind':'theorem_body' if parents is body_parent else 'all_references','nodes':[names[k] for k in path]}
    # Include direct root edges, even if they are not on watched paths.
    focus.update(edges[0]); focused_edges.update((0,j) for j in edges[0])
    out.mkdir(parents=True,exist_ok=True)
    with gzip.open(out/'declarations.tsv.gz','wt',encoding='utf8',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['id','name','module','kind']);w.writerows(zip(range(N),names,owners,kinds))
    with gzip.open(out/'edges.tsv.gz','wt',encoding='utf8',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n'); w.writerow(['from','to','theorem_body'])
        for i,e in enumerate(edges):
            b=set(bodies[i]);w.writerows((i,j,int(j in b)) for j in e)
    with (out/'modules.tsv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['module','declarations']);w.writerows(sorted(module_counts.items()))
    with (out/'module-edges.tsv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n'); w.writerow(['from','to','references','theorem_body_references']);w.writerows((a,b,n,body_module_edges[a,b]) for (a,b),n in sorted(module_edges.items()))
    # Index of selected declarations for fast Wolfram loading; complete graph stays on disk.
    summary={'status':'PUBLISHED_CLOSURE_MATCH' if strict else 'SYNTHETIC_ONLY',
             'root':ROOT,'declarations':N,'modules':len(module_counts),'axioms':axioms,
             'edges':sum(map(len,edges)),'theorem_body_edges':sum(map(len,bodies)),
             'module_edges':len(module_edges),'closure_name_owner_sha256':closure_digest,
             'trace_sha256':file_sha(src), 'focus_nodes':[names[i] for i in sorted(focus)],
             'focus_edges':[[names[i],names[j]] for i,j in sorted(focused_edges)],
             'watched_paths':paths,'missing_watched_names':[n for n in WATCH if n not in paths],
             'largest_modules':[list(p) for p in module_counts.most_common(15)]}
    write_json(out/'graph-summary.json',summary)
    print('GRAPH',summary['status'],N,'declarations;',len(module_counts),'modules;',summary['edges'],'edges',flush=True)
    return summary

def file_sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('trace',type=Path);ap.add_argument('out',type=Path); a=ap.parse_args();summarize(a.trace,a.out)
