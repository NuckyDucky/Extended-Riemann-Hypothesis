"""Compare independent form, factorization, and Frobenius readings at discriminant -23."""
from pathlib import Path
from math import isqrt, prod
from collections import Counter
import json, hashlib
N=200000
assert __debug__
root=Path(__file__).resolve().parent
# The positive eigenvalues of both Gram matrices exceed 1/2.
# For each norm the bounds follow also by completing the two squares.
def forms(a,c):
    f=[0]*(N+1)
    for y in range(-isqrt(4*a*N//23),isqrt(4*a*N//23)+1):
        D=isqrt(4*a*N-23*y*y)
        for x in range(-((D+y)//(2*a)),(D-y)//(2*a)+1):
            t=a*x*x+x*y+c*y*y
            assert 0<=t<=N
            f[t]+=1
    return f
A= forms(1,6)
B= forms(2,3)
# Independent counts by full Dirichlet inverse and factorization fiber.
spf=list(range(N+1))
for p in range(2,isqrt(N)+1):
    if spf[p]==p:
        for k in range(p*p,N+1,p):
            if spf[k]==k: spf[k]=p
def factor(n):
    f={}
    while n!=1:
        p=spf[n]
        f[p]=f.get(p,0)+1
        n//=p
    return f
def row(v):
    assert v[1]==1
    inv=[0]*(N+1)
    inv[1]=1
    for d in range(1,N+1):
        b=inv[d]
        if b:
            for j in range(2,N//d+1):
                inv[d*j]-=b*v[j]
    M0=[0]*(N+1)
    M1=[Counter() for _ in range(N+1)]
    for r in range(1,N+1):
        if v[r]:
            f=factor(r)
            for d in range(1,N//r+1):
                z=inv[d]*v[r]
                if z:
                    M0[d*r]+=z
                    for p,j in f.items():
                        M1[d*r][p]+=j*z
    assert M0[1]==1 and all(t==0 for t in M0[2:])
    return [{k:v for k,v in c.items() if v} for c in M1]
assert all(a%2==0 and b%2==0 for a,b in zip(A[1:],B[1:]))
L0=row([(a+2*b)//2 for a,b in zip(A,B)])
L1=row([(a-b)//2 for a,b in zip(A,B)])
# Frobenius acts as u -> u^p on the three roots of t^3-t-1.
# Count its fixed roots with polynomial gcd over F_p.
def mul(x,y,p):
    z=[0]*5
    for i,a in enumerate(x):
        for j,b in enumerate(y):
            z[i+j]+=a*b
    for i in (4,3):
        z[i-3]+=z[i]
        z[i-2]+=z[i]
    return [t%p for t in z[:3]]
def trim(x):
    while x and x[-1]==0: x.pop()
    return x
def roots(p):
    b=[0,1,0]
    a=[1,0,0]
    n=p
    while n:
        if n&1:a=mul(a,b,p)
        b=mul(b,b,p)
        n//=2
    a[1]=(a[1]-1)%p
    x=[p-1,p-1,0,1]
    y=trim(a)
    while y:
        inv=pow(y[-1],-1,p)
        while len(x)>=len(y):
            t=x[-1]*inv%p
            for i,c in enumerate(y): x[i+len(x)-len(y)]=(x[i+len(x)-len(y)]-t*c)%p
            trim(x)
        x,y=y,x
    return len(x)-1
counts=Counter()
samples={}
orders={}
for p in range(2,N+1):
    if spf[p]!=p:continue
    r=roots(p)
    if p==23:
        assert r==2 and (A[p],B[p])==(2,0)
        orders[p]=0
        continue
    o=orders[p]={3:1,1:2,0:3}[r]
    assert (A[p],B[p])=={1:(4,0),2:(0,0),3:(0,2)}[o]
    # Four times the identity and fixed three-cycle densities.
    assert 6*A[p]//4==(6 if o==1 else 0)
    assert 6*B[p]//4==(3 if o==3 else 0)
    if p>23:counts[{1:"identity",2:"transposition",3:"turn"}[o]]+=1
    if p in (29,31,37,41,59,101):
        samples[p]=dict(A=A[p],B=B[p],cubic_roots=r,order=o)
checks=Counter()
for n in range(2,N+1):
    f=factor(n)
    if len(f)>1:
        assert not L0[n] and not L1[n]
        checks["multifactor_vanish"]+=1
        continue
    p,j=next(iter(f.items()))
    m=L0[n].get(p,0)
    a=L1[n].get(p,0)
    assert L0[n]==({p:m} if m else {}) and L1[n]==({p:a} if a else {})
    o=orders[p]
    if p==23:
        assert (m,a)==(1,1)
        checks['ramified_powers']+=1
    else:
        e=1 if j%o==0 else o
        assert (m,a)=={1:(2,2),2:(0,0),3:(2,-1)}[e]
        checks["unramified_powers"]+=1
    # Exact polynomial coefficients of both sides in theta. At 23 add the inertia correction.
    c=int(p==23)
    assert (m*m,-2*m*a,a*a)==(2*m-c,-4*a+2*c,m+a-c)
    assert (m+2*a)*(m-a)==0
    if j==1 and p>23:
        assert (2*(m+2*a),2*(m-a))==(3*A[p],3*B[p])
        checks["endpoint_pairs_above_23"]+=1
    if j==1 and p!=23 and p**3<=N:
        m2,a2=L0[p*p].get(p,0),L1[p*p].get(p,0)
        m3,a3=L0[p**3].get(p,0),L1[p**3].get(p,0)
        # Coefficients of R1-R3=6 theta*T and R2-R1=6(1-theta)*S in units log p.
        assert (m-m3,a3-a)==(0,m-a)
        assert (m2-m,a-a2)==((2,-2) if o==2 else (0,0))
        checks["first_three_powers"]+=1
result=dict(N=N,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            prime_classes_above_23=dict(counts),checks=dict(checks),samples=samples)
(root/"Match.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
print(result)
