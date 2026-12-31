"""Independent read-only checks. Use python -B Check.py. Requires pypdf."""
from pathlib import Path
from hashlib import sha256
from collections import Counter, defaultdict
import json, re, zlib
from itertools import combinations_with_replacement
from math import prod
from pypdf import PdfReader

if not __debug__:
    raise RuntimeError("enable assertions")
root = Path(__file__).resolve().parents[3] / "hex-final31"
def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))
v = read(root/"Verified.json")
for doc, sha in v['pdf'].items():
    pdf = root / 'papers' / doc
    assert sha256(pdf.read_bytes()).hexdigest() == sha
    saved = re.split(r'(?m)^PAGE \d+\s*$',pdf.with_suffix('.txt').read_text(encoding='utf-8-sig'))[1:]
    pages = PdfReader(pdf).pages
    def compact(s):
        return ''.join(s.split())
    matched = [i+1 for i,p in enumerate(pages) if compact(p.extract_text()) == compact(saved[i])]
    print(doc, 'pdf vs saved text, whitespace ignored', matched,'of',len(pages))

def graphs(subdir):
    path = root / subdir
    w = read(path/'Workflow.json')
    packed = Path(w['evidence']['graph']).read_bytes()
    assert sha256(packed).hexdigest() == w['graph']['sha256']
    records = [row.split('\t') for row in zlib.decompress(packed).decode().split('\n') if row]
    names = [r[0] for r in records]
    index = {s:i for i,s in enumerate(names)}
    assert len(names) == len(index)
    adj = [tuple(map(int,r[3].split(','))) if r[3] else () for r in records]
    assert all(0<=j<len(names) for row in adj for j in row)
    print('graph',w['module'],len(names),'nodes',w['loaded']['revision'])
    for file in sorted(path.glob('*Audit.json')):
        a = read(file)
        if a['name'] not in v['audits']:
            continue
        assert a['graph_sha256']==w['graph']['sha256'] and a['revision']==w['loaded']['revision']
        start = index[a['name']]
        active = {start}
        done = set()
        order = []
        stack = [(start,iter(adj[start]))]
        back = []
        while stack:
            i,it = stack[-1]
            j = next(it,None)
            if j is None:
                stack.pop()
                active.remove(i)
                done.add(i)
                order.append(i)
            elif j in active:
                back.append((i,j))
            elif j not in done:
                active.add(j)
                stack.append((j,iter(adj[j])))
        reached = {names[i] for i in done}
        assert len(done)-1 == a['reached'] == v['audits'][a['name']]
        assert {names[i] for i in done if records[i][1]=='axiom'} == {'Classical.choice','propext','Quot.sound'}
        assert not (set(['sorryAx','Lean.ofReduceBool','Lean.trustCompiler']) & reached)
        for required,chain in a.get('required_paths',{}).items():
            assert chain[0]==a['name'] and chain[-1]==required
            assert all(index[t] in adj[index[s]] for s,t in zip(chain,chain[1:]))
        print(a['name'],len(done)-1,'dependencies excluding start, DFS back edges',len(back))
        if a['name'].endswith('.integer_grid'):
            # Second pass of Kosaraju to classify every strongly connected component.
            rev = defaultdict(list)
            for i in done:
                for j in adj[i]:
                    rev[j].append(i)
            assigned = set()
            cyclic = []
            for i in reversed(order):
                if i in assigned:
                    continue
                component = {i}
                stack2 = [i]
                assigned.add(i)
                while stack2:
                    for j in rev[stack2.pop()]:
                        if j not in assigned:
                            component.add(j)
                            assigned.add(j)
                            stack2.append(j)
                if len(component)>1 or i in adj[i]:
                    cyclic.append(component)
            assert assigned==done
            kinds=Counter(records[k][1] for c in cyclic for k in c)
            print('cyclic components',len(cyclic),'member kinds',kinds)
            assert set(kinds)=={'constructor','inductive'}
            print('back edge kinds',Counter((records[i][1],records[j][1]) for i,j in back))
            print('back edge modules',Counter(records[i][2] for i,j in back).most_common(8))
            print('project back edges',[(names[i],names[j]) for i,j in back if any(names[k].startswith(('E31.','SuperZeta.')) for k in (i,j))])
        if a['name'].split('.')[-1] in ['data','ratio','decode']:
            assert all(t in index and t not in reached for t in ['SuperZeta.QuartetShiftContinuation.upper','SuperZeta.MellinFilter31.poles','SuperZeta.MellinRootPeeling.successiveReadings'])
            print('project names',sorted(s for s in reached if s.startswith(('SuperZeta.','E31.'))))
for sub in ['','hankel','grid']:
    graphs(sub)

P = [(0,1,-1),(-1,0,1),(1,-1,0),(0,1,1),(1,0,1),(1,1,0)]
Q = [P[i]+P[(i+3)%6] for i in range(6)]
assert all(sum(a*b for a,b in zip(u,w)) == 4*(i==j) for i,u in enumerate(Q) for j,w in enumerate(Q))
T = [1,4,7,-1,-4,-7]
for i,(p,h,d) in enumerate([(127,4,5),(31,4,-1),(151,4,-7),(41,2,3),(29,2,-3),(233,2,-9)]):
    assert all(p%j for j in range(2,p)) and p==2*h*h+h*d+3*d*d
    assert [j for j,m in enumerate([8,2,14,6,12,0]) if (m*h-d)%9==0]==[i]
    assert (5*h+d - T[i]*(7*h+3*d))%9==0 and (7*h+3*d)%3!=0
print('Gram 4I and six prime witnesses OK')
def moves(text):
    x,y=text.split('=')
    return [tuple(s.count(k) for k in 'abcozk') for s in [x,y]]
systems=[list(map(moves,rels.split())) for rels in ['aoz=bkk azz=cok bzk=coo','aazzz=bckkk abzzz=ccooo acooo=bbkkk']]
seen=0
for length in range(13):
    totals=[defaultdict(list),defaultdict(list)]
    for idx in combinations_with_replacement(range(6),length):
        c=tuple(idx.count(i) for i in range(6))
        v=tuple(sum(P[i][j] for i in idx) for j in range(3))
        t=prod(T[i] for i in idx)%9
        totals[0][v].append(c)
        totals[1][(v,t)].append(c)
        seen+=1
    for j,table in enumerate(totals):
        for fiber in table.values():
            if len(fiber)==1:
                continue
            todo=[fiber[0]]
            done=set(todo)
            while todo:
                w=todo.pop()
                for a,b in systems[j]:
                    for r,s in [(a,b),(b,a)]:
                        q=tuple(x-y+z for x,y,z in zip(w,r,s))
                        if min(q)>=0 and q not in done:
                            done.add(q)
                            todo.append(q)
            assert done==set(fiber)
        if length <= [3,5][j]:
            assert sorted(sorted(u) for u in table.values() if len(u)>1) == (sorted(sorted(u) for u in systems[j]) if length == [3,5][j] else [])
print('Move connectivity in both systems through degree 12, multisets',seen)
