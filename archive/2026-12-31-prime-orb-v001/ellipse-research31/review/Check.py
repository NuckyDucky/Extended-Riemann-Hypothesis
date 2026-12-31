"""Independent exact checks for Dual.md and focused adversarial checks of the handoff."""
from hashlib import sha256
from math import gcd,isqrt,comb
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter
import json
if not __debug__:
    raise RuntimeError("Run without -O")
start = perf_counter()
N=20000
# Use x>=0 rather than ordered pairs, solve the quadratic in y on each norm.
# 4C n = (2Cy+x)^2+23x^2. Positive x selects one of each antipodal pair.
def count(A,C):
    out=[0]*(N+1)
    for x in range(1,isqrt(4*C*N//23)+1):
        for n in range((23*x*x+4*C-1)//(4*C),N+1):
            t=4*C*n-23*x*x
            k=isqrt(t)
            if k*k==t:
                out[n]+=int((k-x)%(2*C)==0)+int(k>0 and (k+x)%(2*C)==0)
    for y in range(1,isqrt(N//C)+1):
        out[C*y*y]+=1
    return out
A=count(1,6)
B=count(2,3)
a=[x-y for x,y in zip(A,B)]
m=[x+2*y for x,y in zip(A,B)]
assert [j for j in range(1,24) if a[j]]==[1,2,3,6,8,13,16,23]
assert sum(a[:24])==0 and sum(F(a[j],j) for j in range(1,24))==F(5201,14352)
def stress(c,lim,absolute=False):
    best=(F(-1),None)
    hist=[0]*c
    for j in range(1,lim+1):
        hist[j%c]+=abs(a[j]) if absolute else a[j]
        ratio=F(sum(map(abs,hist))**2,c*c*j)
        if ratio>best[0]:
            best=(ratio,j)
        assert ratio<=1
    return [str(best[0]),best[1]]
small=[stress(1,827),stress(2,63),stress(3,63),stress(4,63,True)]
assert small==[['1',1],['1/2',2],['1/3',3],['169/248',62]]
# Closed endpoints and singleton rows. Center measured in eighths.
for s in range(-20,21):
    p=-3*s-(4 if s%2==0 else 0)
    for width in range(257):
        lo=-((-(8*p-width))//64)
        hi=(8*p+width)//64
        err=abs((hi-lo+1)*32-width)
        assert err<=[32,24,16,24][s%4]
        for c in range(1,10):
            counts=[0]*c
            for i in range(lo,hi+1):
                counts[i%c]+=1
            lhs=sum(abs(k*c*32-width) for k in counts)
            assert lhs<=16*(c*c+c%2)
# Second-moment identity and finite cube.
def conv(x,y):
    z=[0]*(N+1)
    for i in range(1,N+1):
        if x[i]:
            for j in range(1,N//i+1):
                z[i*j]+=x[i]*y[j]
    return z
sq=[0]*(N+1)
for i in range(1,isqrt(N)+1):
    if i%23:
        n=i*i
        while n<=N:
            sq[n]=1
            n*=23
ma=conv(m,a)
assert ma==conv([x*x for x in a],sq)
# q and b directly from local factors. Verify inverse and square-inflation separately.
b=[0,1]+[None]*(N-1)
q=b[:]
for i in range(2,N+1):
    p=next((j for j in range(2,isqrt(i)+1) if i%j==0),i)
    d=i//p
    if d%p:
        b[i],q[i]=-a[p]*b[d], a[p]*q[d]
    elif (d//p)%p:
        b[i],q[i]=(m[p]-1)*b[d//p],int(p!=23)*q[d//p]
    else:
        b[i],q[i]=0,0
assert conv(a,b)==[0,1]+[0]*(N-1)
b2=[0]*(N+1)
for j in range(1,isqrt(N)+1):
    b2[j*j]=b[j]
assert conv(b2,a)==q
u=list(map(abs,b))
assert u==list(map(abs,q))
left=conv(u,conv(u,u))
right=conv(m,ma)
assert all(x<=y for x,y in zip(left,right))
assert (q[961],q[1369],b[961],b[1369])==(1,1,1,-1)
# Test both finite identities (5), using a completely additive integer weight
# instead of log to avoid any rounding. No asymptotic estimate is inferred.
O=[0,0]
for j in range(2,N+1):
    p=next((k for k in range(2,isqrt(j)+1) if j%k==0),j)
    O.append(1+O[j//p])
da=[x*y for x,y in zip(a,O)]
la=conv(b,da)
unit=[0,1]+[0]*(N-1)
for r in range(2,9):
    Y=next(i for i in range(1,N+1) if (i+1)**r>N)
    M=[x if i<=Y else 0 for i,x in enumerate(b)]
    P=conv(a,M)
    temp=M
    rhs=[0]*(N+1)
    for j in range(1,r+1):
        k=(-1)**(j+1)*comb(r,j)
        for i,x in enumerate(temp):
            rhs[i]+=k*x
        if j<r:
            temp=conv(temp,P)
    assert rhs==b and conv(rhs,da)==la
    assert (Y+1)**r>N>=Y**r
assert all(sum(pair)==0 for pair in zip(conv(b,la),[x*y for x,y in zip(b,O)]))
# Verify dual modular map exactly across all points, both forms, even and 23-adic.
moduli=sorted(set(range(1,33))|{40,46,69,92,115,128,529,1058})
checks=0
for v in moduli:
    hist=[]
    g=gcd(v,23)
    for A,C in [(1,6),(2,3)]:
        count=[0]*(v*v)
        hh=[0]*v
        for x in range(v):
            for y in range(v):
                k,l=(2*A*x+y)%v,(x+2*C*y)%v
                s=(A*x*x+x*y+C*y*y)%v
                n=C*k*k-k*l+A*l*l
                if g==23:
                    assert n%23==0 and n//23%v==s
                else:
                    assert (n-23*s)%v==0
                count[k*v+l]+=1
                hh[s]+=1
                checks+=1
        for k in range(v):
            for l in range(v):
                n=C*k*k-k*l+A*l*l
                assert count[k*v+l]==(g if n%g==0 else 0)
        hist.append(hh)
    assert hist[0]==hist[1]
print(json.dumps(dict(result="PASS",limit=N,small=small,dual_moduli=moduli,
    dual_vectors=checks,closed_intervals=41*257,interval_moduli=9,
    cube_strict=sum(x<y for x,y in zip(left,right)),balanced_orders=list(range(2,9)),
    sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
    elapsed=round(perf_counter()-start,3)),indent=2))

