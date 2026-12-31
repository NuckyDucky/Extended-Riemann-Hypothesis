"""Adversarial exact checks over the existing ordered-root multiplication table.
DigitCase chooses test exponents numerically. All quotient, carry and rotation
checks below use integers only and test the selected algebraic elements."""
from pathlib import Path
from itertools import product
from contextlib import redirect_stdout
import io,json,hashlib
import DigitCase as d
with redirect_stdout(io.StringIO()):
    import FieldCosts as f
here=Path(__file__).resolve().parent
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
tree={x['path']:x['sha'] for x in json.loads((here/'PinTree.json').read_text())}
pins={}
for stem in ('DigitSum/Estimates','DigitSum/Carry','DigitSum/Successor','Primes/Digit/Basic','Primes/Digit/Defs','Primes/Digit/Box','Primes/Digit/Exists','Comparison/DigitIndex'):
    name=stem+'.lean'
    raw=(here/'pin'/name).read_bytes()
    h=blob(raw)
    assert h==tree[name]
    pins[name]=h
alpha=(12,2,0,-1,0,3)
assert f.norm(alpha)==d.q
def act(g,x):return f.add(*(f.scale(v,t) for v,t in zip(x,g)))
def power(z,n):
    if n<0:return power(f.sub(f.mul(z,z),f.one),-n)
    a=f.one
    while n:
        if n&1:a=f.mul(a,z)
        n>>=1
        if n:z=f.mul(z,z)
    return a
def beta(j,raw=False):
    z=power(alpha,j)
    if raw:return z
    s=d.example(j)
    return f.mul(f.mul(z,power(f.x,s['i'])),power(f.y,s['k']))
def round_down(u,n):return (2*u+n-1)//(2*n)
def divround(v,n):return tuple(round_down(a,n) for a in v)
def ring(j,raw=False):
    z=beta(j,raw)
    q=d.q**j
    inv=f.one
    for g in f.autos[1:]:inv=f.mul(inv,act(g,z))
    assert f.mul(inv,z)==f.scale(q,f.one)
    def nearest(a):return divround(f.mul(inv,a),q)
    def rep(a):return f.sub(a,f.mul(z,nearest(a)))
    def exact(a):
        c=nearest(a)
        assert f.mul(c,z)==a
        return c
    return z,rep,exact
def cube(j):
    z,rep,exact=ring(j)
    seen=set()
    for v in product((-1,0,1),repeat=6):
        u=divround(f.mul(z,v),3)
        t=f.sub(f.mul(z,v),f.scale(2,u))
        if rep(t)!=t or rep(u)!=u:continue
        c=exact(f.add(u,u,t))
        assert c==v
        seen.add(c)
    return len(seen)
def rotation(j):
    z,rep,exact=ring(j)
    v=f.add(f.x,f.scale(-1,f.y),f.scale(2,f.x2y))
    w=f.add(f.one,f.mul(z,v))
    assert rep(w)==rep(f.one)
    assert f.norm(v)%d.q
    hits=[i for i,g in enumerate(f.autos) if rep(act(g,w))==rep(f.one)]
    assert hits==[0]
    return hits
def raw_size(j):

    # Improve the sample w to almost q^((j−1)/6) by integer sixth root.
    a,b=0,12**j
    q=d.q**(j-1)
    while b-a>1:
        c=(a+b)//2
        if c**6<=q:a=c
        else:b=c
    w=f.scale(a,f.one)
    sizes=[]
    for raw in (False,True):
        z,rep,exact=ring(j,raw)
        u=rep(w)
        sizes.append(max(map(abs,exact(f.sub(w,u)))))
    return sizes
out=dict(q=d.q,pins=pins,sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    cubes={j:cube(j) for j in (1,2,4,8)},stabilizers={j:rotation(j) for j in (1,2,5,10,100)},
    carry_max_coordinates_balanced_then_raw={j:raw_size(j) for j in (10,50,100,250,500,1000)})
assert all(out["cubes"][j]==729 for j in (2,4,8))
print(json.dumps(out,indent=2))

