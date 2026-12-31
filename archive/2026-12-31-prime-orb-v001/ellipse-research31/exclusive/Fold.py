"""Independent finite tests for Fold.md, plus quadrature of the limiting integral."""
import cmath, hashlib, itertools, json, math
from fractions import Fraction
from pathlib import Path
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
N=150000
A,B,prim=[0]*(N+1),[0]*(N+1),[0]*(N+1)
r=math.isqrt(2*N)
for x in range(-r,r+1):
    for y in range(-r,r+1):
        a=x*x+x*y+6*y*y
        b=2*x*x+x*y+3*y*y
        if 0<a<=N:
            A[a]+=1
        if 0<b<=N:
            B[b]+=1
            if math.gcd(x,y)==1:
                prim[b]+=1
spf=list(range(N+1))
for p in range(2,math.isqrt(N)+1):
    if spf[p]==p:
        for i in range(p*p,N+1,p):
            if spf[i]==i:
                spf[i]=p
def blocks(n):
    f=[]
    while n>1:
        p=spf[n]
        m=1
        while n%p==0:
            n//=p
            m*=p
        f.append(m)
    return sorted(f)
def w(r,d):
    # Rational, with exact symmetry and cutoff ratio 2. Smoothness is unnecessary here.
    if 2*r<=d:return 0
    if r>=2*d:return 1
    return Fraction(2*r-d,r+d)
def subs(f):
    for a in range(len(f)+1):
        for s in itertools.combinations(f,a):
            yield math.prod(s), (-1)**a
hist={}
turn=0
for n in range(2,N+1):
    f=blocks(n)
    k=len(f)
    test=A[n]==0 and B[n]==2 and prim[n]==2 and n%23!=0
    genuine=spf[n]==n and A[n]+2*B[n]==4 and A[n]-B[n]==-2
    assert test==genuine
    turn+=test
    t=sum(e*w(n//d,d) for d,e in subs(f))
    if k==1:assert t==1
    if k%2==0:assert t==0
    if k>=2 and f[-1]**2>=2*n:assert t==0
    if k==3 and 2*f[-1]**2<=n:assert t==-2
    q=f[0]
    u=0
    for d,e in subs(f[1:]):
        r=n//(q*d)
        diff=w(q*r,d)-w(r,q*d)
        assert diff>=0
        if diff:
            assert max(d,r)**2<2*n
            assert max(d,r)<2*q*min(d,r)
        u+=e*diff
    assert t==u
    if t:
        hist[k]=hist.get(k,0)+1

def contour(start,slope):
    xx,weights=np.polynomial.legendre.leggauss(40)
    pts=[];ds=[]
    for a,b in [(0,1),(1,4),(4,16),(16,64),(64,192)]:
        for sign in [1,-1]:
            v=-slope+sign*1j
            pts.extend(start+v*((a+b)+(b-a)*xx)/2)
            ds.extend((b-a)*weights*v*sign/(4j*math.pi))
    return np.array(pts),np.array(ds)
u,du=contour(3,1)
v,dv=contour(1,2)
base=np.exp((u[:,None]+v[None,:])/2)*du[:,None]*dv[None,:]
ker=u[:,None]-v[None,:]
checks=[]
for z in [0,1,2,.5,-.3,.125+.375j,1.75-.25j]:
    mat=base*u[:,None]**z*v[None,:]**(-z)
    expect=cmath.sin(math.pi*z)/math.pi
    e1=abs((mat/ker).sum()-expect)
    e2=abs(mat.sum()+4*z*expect)
    assert max(e1,e2)<1e-10
    checks.append(dict(z=str(z),core_error=e1,correction_error=e2))
print(json.dumps(dict(sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    n_range=[2,N],turn_primes=turn,nonzero_by_omega=hist,quadrature=checks),indent=2))
