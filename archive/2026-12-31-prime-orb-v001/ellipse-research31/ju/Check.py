from math import isqrt
from collections import Counter,defaultdict
from itertools import product
import json
B=100000
pr=bytearray(b'\x01')*(B+1)
for d in range(2,isqrt(B)+1):
    if pr[d]:pr[d*d::d]=bytes(len(pr[d*d::d]))
turn=set()
for x,y in product(range(-isqrt(B),isqrt(B)+1),repeat=2):
    n=2*x*x+x*y+3*y*y
    if 23<n<=B and pr[n]:turn.add(n)
def sf(n):
    i=2
    while i*i<=n:
        while n%(i*i)==0:n//=i*i
        i+=1
    return n
def mul(x,y):
    a,b,c,d=x
    w,i,j,k=y
    return (a*w-b*i-c*j-d*k,a*i+b*w+c*k-d*j,a*j-b*k+c*w+d*i,a*k+b*j-c*i+d*w)
def bar(q):return (q[0],-q[1],-q[2],-q[3])
def scale(q,m):return tuple(m*t for t in q)
r=(-1,1,1,1)
a=(1,1,0,0)
u=mul(mul(bar(a),r),a)
assert mul(mul(r,r),r)==(8,0,0,0)
assert mul(mul(r,(0,1,2,3)),bar(r))==(0,8,12,4)
groups=defaultdict(list)
for p in sorted(turn):
    n=4*p-1
    D=sf(n)
    assert D%8==3 and n==D*isqrt(n//D)**2
    groups[D].append(p)
    # u/2 has vector coordinates each +-1
    beta=(2*p-1,*(v//2*isqrt(n//3) for v in u[1:]))
    assert (sum(t*t for t in beta[1:])==n)==(D==3)
    assert mul(beta,u)==mul(u,beta)
assert 23 not in groups
for p in (29,31,41):
    assert p in turn
    n=4*p-1
    for x,y in product(range(isqrt(n)+1),repeat=2):
        z=isqrt(max(0,n-x*x-y*y))
        if x*x+y*y+z*z==n:
            for signs in product((-1,1),repeat=3):
                v=(0,x*signs[0],y*signs[1],z*signs[2])
                assert mul(v,u)!=mul(u,v)
print(json.dumps(dict(bound=B,turns=len(turn),classes=len(groups),compatible=groups[3],max_size=max(map(len,groups.values())),sample={p:sf(4*p-1) for p in [29,31,41]},axis_twice=u),indent=2))
# Exact test of the 1+r criterion over each ordering of three compatible primes.
from itertools import permutations
from functools import reduce
def commute(q):return mul(q,u)==mul(u,q)
checks=0
for ps in permutations(groups[3][:3]):
    for flips in product((0,1),repeat=3):
        bs=[]
        for p,f in zip(ps,flips):
            d=isqrt((4*p-1)//3)
            bs.append((2*p-1,d,d,d if f else -d))
        gs=[(2*p*p-b[0],*(-t for t in b[1:])) for p,b in zip(ps,bs)]
        def ok(mask):
            return commute(reduce(mul,(b if f else g for b,g,f in zip(bs,gs,mask))))
        masks=list(product((0,1),repeat=3))
        assert all(ok(m) for m in masks if sum(m)<=1)==all(ok(m) for m in masks)==(not any(flips))
        checks+=1
assert checks==48
