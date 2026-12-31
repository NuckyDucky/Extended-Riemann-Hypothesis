"""Independent checks for Critical and AllModuli. Integer certificates and floating diagnostics."""
from fractions import Fraction as Q
from math import exp, log, gcd, isqrt, prod, fsum, gamma
import json
if not __debug__: raise RuntimeError("Assertions needed")
M=10000
a=[0]*(M+1)
for i in range(-isqrt(2*M),isqrt(2*M)+1):
    for j in range(-isqrt(2*M),isqrt(2*M)+1):
        for n,w in ((i*i+i*j+6*j*j,1),(2*i*i+i*j+3*j*j,-1)):
            if 0<n<=M:a[n]+=w
assert all(x%2==0 for x in a)
a=[x//2 for x in a]
b=[0]*(M+1)
b[1]=1
for d in range(1,M+1):
    for k in range(2,M//d+1): b[d*k]-=b[d]*a[k]
S=sum(a)
Hlow=Q(sum(10**12*a[n]//n for n in range(1,M+1)),10**12)-Q(S,M)-Q(14,100)
assert Hlow>Q(2284,10000)
def plus(*terms):return [sum(z) for z in zip(*terms)]
def times(x,y):
    return [sum(x[j]*y[k-j] for j in range(k+1)) for k in range(4)]
def scale(x,c):return [q*c for q in x]
def shift(x):return [Q(0)]+x[:3]
one=[Q(1),Q(0),Q(0),Q(0)]
def series(r):
    lam=r
    for _ in range(4):
        u=shift(lam)
        lam=plus(r,u,scale(times(u,u),Q(1,2)),scale(times(times(u,u),u),Q(1,3)))
    u=shift(lam)
    v=shift(plus(one,u,times(u,u)))
    val=plus(lam,one,v,scale(times(v,v),2),scale(times(times(v,v),v),6))
    return lam,val
lam,bracket=series(scale(one,-1))
assert lam==[-1,-1,Q(-1,2),Q(1,6)]
assert bracket==[0,0,Q(1,2),Q(13,6)]
for u,v in [(2,-1),(5,12),(Q(-1,2),-4)]:
    assert series([Q(-1),0,Q(u),Q(v)])[1]==[0,0,Q(1,2)+u,Q(13,6)+u+v]
primes=[p for p in range(2,M+1) if all(p%k for k in range(2,isqrt(p)+1))]
profiles=[]
for D in [100,1000,10000]:
    for label,c in [('unit',1),('60',60),('all',prod(p for p in primes if p<=D)),('early',prod(p for p in primes if p*p<=D))]:
        def f(n):return abs(b[n])/gcd(c,n*n)
        H=fsum(f(i)/i for i in range(1,D+1))
        W=1
        mu=0
        h=[0.]*(D+1)
        h[1]=1
        for p in primes:
            if p>D:break
            t=f(p)/p
            mu+=t
            W*=1+t+((1 if p!=23 else 0)/(gcd(c,p**4)*p*p))
            if not t: continue
            for n in range(1,D//p+1):
                if n%p==0 or not h[n]:continue
                w=h[n]
                m=n*p
                k=1
                while m<=D:
                    w*=t/k
                    h[m]=w
                    k+=1
                    m*=p
        F=fsum(h)*exp(-mu)
        assert H<=W+1e-10 and 0<F<1.000000001
        profiles.append(dict(D=D,modulus=label,ratio=H/W,poisson=F,scaled_error=(H/W-F)*log(D)))
out=dict(S=S,lower_A=str(Hlow),lam=list(map(str,lam)),bracket=list(map(str,bracket)),
         lower_constant=exp(-0.57721566490153286*2/3)/gamma(5/3),profiles=profiles)
print(json.dumps(out,indent=2))
