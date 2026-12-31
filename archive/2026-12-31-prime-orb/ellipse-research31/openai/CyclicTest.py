"""Exact S3 specialization checks with no external dependencies."""
from fractions import Fraction as Q
from itertools import permutations,product
from math import isqrt
import json,hashlib
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def mul(x,y):
    a,b=x;c,d=y
    return a*c-6*b*d,a*d+b*c+b*d
def norm(x):
    a,b=x;return a*a+a*b+6*b*b
def determinant(a,b,c):
    # Columns are multiplication of 1,θ,θ² by a+bθ+cθ²
    t=add(a,c);u=add(b,c)
    return add(sub(mul(a,sub(mul(t,t),mul(b,u))),mul(c,sub(mul(b,t),mul(c,u)))),mul(b,sub(mul(b,b),mul(c,t))))
def generator(q):
    assert all(q%d for d in range(2,isqrt(q)+1))
    for l in range(1,4):
        for A,B,C,D,E,F in product(range(-l,l+1),repeat=6):
            a,b,c=(A,B),(C,D),(E,F)
            n=determinant(a,b,c)
            if norm(n)==q:return [a,b,c,n]
    return None
def compose(x,y):return tuple(x[i] for i in y)
G=list(permutations(range(3))); e=G[0]
def inv(x):return tuple(x.index(i) for i in e)
def order(x):return 1 if x==e else 2 if compose(x,x)==e else 3
def rooted(p):
    roots=[x for x in range(p) if (x**3-x-1)%p==0]
    if p==23:
        assert roots==[3,10] and (3*10**2-1)%23==0
        return roots
    t={0:3,1:2,3:1}[len(roots)]
    assert (1 if t!=2 else 22)==pow(p,11,23)
    return roots
# Character table and normalized weights on every power
weights=(Q(1),Q(1,3),Q(1,2))
for x,h in product(G,G):
    places={}
    for y in G:
        z=compose(compose(inv(y),x),y)
        places[z]=places.get(z,0)+1
    assert all(n==order(x) or order(x)==1 for n in places.values())
    assert Q(places.get(inv(h),0),6)==(weights[order(h)-1] if order(h)==order(x) else 0)
    v=e
    for j in range(1,13):
        v=compose(v,x); t=order(v)
        b= -1 if t==2 else 1
        c=(2,0,-1)[t-1]
        f=(Q(1+b+2*c,6),Q(1-b,6),Q(1+b-c,6))
        assert f==tuple(w if i+1==t else 0 for i,w in enumerate(weights))
# At 23 invariants
assert (Q(1+2,6),Q(1,6),Q(1-1,6))==(Q(1,2),Q(1,6),0)
for a,b,c in product(range(7),repeat=3):
    m=a+b+2*c
    r1,r2,r3=Q(-m,6),Q(b-a,6),Q(c-a-b,6)
    assert r1+3*r2+2*r3==-a and r3-r1==Q(c,2)
    assert max(map(abs,(r1,r2,r3)))<=Q(m,6)
for p in [2,3,23,29,31,37,59,271]:
    for j in range(2,9):
        assert Q(p**j-1,p-1)-j>=Q(p**j*(p-1),p*p)
assert norm(determinant((0,1),(1,0),(0,0)))==271
print(json.dumps(dict(sha256=hashlib.sha256(open(__file__,'rb').read()).hexdigest(),roots={p:rooted(p) for p in [2,3,23,29,31,37,59,271]},generator_59=generator(59),norm_271=determinant((0,1),(1,0),(0,0)),triples=343),indent=2))
