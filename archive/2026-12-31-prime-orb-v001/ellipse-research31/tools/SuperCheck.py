"""Direct fixed-n log coordinates and floating-point root-mark test."""
from pathlib import Path
from math import log,exp,sqrt,sinh,cosh,sin,acos,asinh,pi,prod,isqrt
from collections import Counter
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / 'fold'))
import Verify as F
N=F.N
def table(mass,z):
    a=F.count(mass)
    mu=[0]*(N+1)
    b=[0]*(N+1)
    c=[Counter() for _ in range(N+1)]
    for d in range(1,N+1):
        mu[d]=int(d==1)-sum(mu[t]*a[d//t] for t in F.divs[d][:-1])
        k=sum(p>z and e==1 for p,e in F.factors[d].items())
        if k<=0 or k%2: continue
        for n in range(d,N+1,d):
            u=2*mu[d]*a[n//d]
            b[n]+=u
            for p,e in F.factors[n//d].items(): c[n][p]+=u*e
    return b,c
def test(z):
    b,c=table(True,z)
    f,g=table(False,z)
    nonzero=0
    for n in range(1,N+1):
        assert b[n]>=abs(f[n])
        for p,e in F.factors[n].items():
            assert c[n][p]>=abs(g[n][p])
            nonzero+=c[n][p]>g[n][p]
            if b[n]>0:
                r=len(F.factors[n])
                assert e*(2**r-2)*c[n][p]==b[n]*((e-1)*e*(2**r-2)+(2**(r-1)-2))
    return dict(z=z,nonzero_positive_coordinates=nonzero)
def root(n):
    y=pi*round(n/pi)
    lo,hi=asinh(y)-1,asinh(y)+1
    for _ in range(50):
        t=(lo+hi)/2
        theta=acos(-t/sinh(t))
        x=cosh(t)*sin(theta)
        if x+theta-pi/2>y: hi=t
        else: lo=t
    return sqrt(x*x+t*t)
def experiment(z):
    L=3*z//2
    prime=bytearray([1])*(L+1)
    for i in range(2,isqrt(L)+1):
        if prime[i]:
            for k in range(i*i,L+1,i): prime[k]=0
    P=[p for p in range(z+1,L+1) if prime[p] and pow(p,11,23)==1]
    cnt=0
    change=0.
    min_gap=9.
    for j,p in enumerate(P):
        for q in P[:j]:
            n=p*q
            if abs(n/pi-round(n/pi))<1/8: continue
            cnt+=1
            rho=root(n)
            min_gap=min(min_gap,abs(n-rho))
            change+=16*sin(sqrt(n)*log(rho/n))**2/n
    return dict(z=z,split=len(P),pairs=len(P)*(len(P)-1)//2,chosen=cnt,min_gap=min_gap,
                increment_over_Z=change,scaled=change*z*z*log(z)**2)
print(json.dumps(dict(limit=N,exact=[test(z) for z in [2,5,23,37]],
                      numeric=[experiment(z) for z in [355,103993]]),indent=2))
