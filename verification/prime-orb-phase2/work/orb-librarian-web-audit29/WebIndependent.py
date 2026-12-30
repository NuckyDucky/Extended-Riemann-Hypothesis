"""Independent stdlib DFS over two fixed exports. No Lean, database or new exports."""
import csv, hashlib, io, json, zlib
from array import array
from collections import Counter
from itertools import combinations
from pathlib import Path

here = Path(__file__).resolve().parent
work = here.parent
phase = work / 'orb-phase2-29/schedules'
prefix = 'OAI.NumberTheory.Transcendence.Tensor.'
fast = work/'orb-librarian-fast29'

def digest(buf):
    return hashlib.sha256(buf).hexdigest()

def check(ok, context):
    if not ok:
        raise ValueError(context)

class Graph:
    def __init__(self, path, pin):
        packed=path.read_bytes()
        check(digest(packed)==pin['sha256'],path)
        raw=zlib.decompress(packed)
        check(digest(raw)==pin['raw_sha256'],path)
        self.name=[]
        self.owner={}
        self.kind={}
        self.adj=[]
        stat=pin['stats']
        for row in io.BytesIO(raw):
            label,kind,module,targets=row.removesuffix(b'\n').split(b'\t')
            name=label.decode()
            check(name and kind and module and name not in self.owner,name)
            ids=array('I',map(int,targets.split(b','))) if targets else array('I')
            check(len(ids)==len(set(ids)) and max(ids,default=0)<stat['nodes'], name)
            self.name.append(name)
            self.owner[name]=module.decode()
            self.kind[name]=kind.decode()
            self.adj.append(ids)
        self.index={n:i for i,n in enumerate(self.name)}
        check(len(self.name)==stat['nodes'] and sum(map(len,self.adj))==stat['edges'],path)
        check(self.kind_count('axiom')==stat['axioms'],path)
        self.seed=set(self.name[:stat['seeds']])

    def kind_count(self,k):
        return sum(t==k for t in self.kind.values())

    def dependencies(self,n):
        return {self.name[j] for j in self.adj[self.index[n]]}

    def closure(self,root):
        # Iterative depth-first traversal. Distances are validated separately.
        pending=[self.index[root]]
        visited=bytearray(len(self.name))
        while pending:
            i=pending.pop()
            if visited[i]:
                continue
            visited[i]=1
            pending.extend(j for j in self.adj[i] if not visited[j])
        return {n for n,i in self.index.items() if visited[i]}

    def check_paths(self,root,paths):
        # Check every proposed witness edge. For minimality use sets of
        # simultaneous frontiers up to the maximum reported distance.
        for target,path in paths.items():
            check(path[0]==root and path[-1]==target,target)
            for a,b in zip(path,path[1:]):
                check(self.index[b] in self.adj[self.index[a]],(a,b))
        layer={self.index[root]}
        seen=set()
        for k in range(max(map(len,paths.values()),default=0)):
            for target,path in paths.items():
                if len(path)==k+1:
                    check(self.index[target] in layer,(root,target,k))
            seen.update(layer)
            layer={j for i in layer for j in self.adj[i]}-seen

    def tensor(self,names):
        return {n for n in names if self.owner[n].startswith(prefix)}

def names_hash(names):
    return digest(''.join(n+'\n' for n in sorted(names)).encode())

def edge_hash(graph,names):
    h=hashlib.sha256()
    for n in sorted(names):
        h.update((n+'\t'+'\t'.join(sorted(graph.dependencies(n)))+'\n').encode())
    return h.hexdigest()

def compare(g,h,base,alt):
    both=base&alt
    moves=Counter()
    moved_names={}
    rows={}
    kinds=[]
    delta=[0,0]
    for n in sorted(both):
        if g.owner[n]!=h.owner[n]:
            moves[(g.owner[n],h.owner[n])]+=1
            moved_names[n]=[g.owner[n],h.owner[n]]
        if g.kind[n]!=h.kind[n]:
            kinds.append(n)
        a,b=g.dependencies(n),h.dependencies(n)
        if a!=b:
            rows[n]=dict(only_joined=sorted(a-b),only_frozen=sorted(b-a))
            delta[0]+=len(a-b)
            delta[1]+=len(b-a)
    left,right=base-alt,alt-base
    delta[0]+=sum(len(g.adj[g.index[n]]) for n in left)
    delta[1]+=sum(len(h.adj[h.index[n]]) for n in right)
    return dict(shared=len(both),only_joined=len(left),only_frozen=len(right),moved_names=moved_names,
                only_joined_sample=sorted(left)[:12],only_frozen_sample=sorted(right)[:12],
                owner_moves=[dict(previous=a,frozen=b,count=c) for (a,b),c in sorted(moves.items())],
                changed_kinds=kinds,changed_outgoing=rows,edge_difference=delta,
                dependency_drift=bool(left or right or kinds or rows),
                owner_only=bool(moves and not (left or right or kinds or rows)))


def read(path, expected=None):
    b=path.read_bytes()
    if expected:
        check(digest(b)==expected,path)
    return json.loads(b)
