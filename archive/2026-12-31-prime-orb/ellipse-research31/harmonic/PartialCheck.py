"""Check partial fold integer coefficients at every product, including both edges."""
from collections import Counter
from functools import cache
from math import prod
from random import Random
import json
N=8000
f=[Counter() for _ in range(N+1)]
div=[[] for _ in range(N+1)]
for d in range(1,N+1):
    prime=d>1 and not f[d]
    for n in range(d,N+1,d):
        div[n].append(d)
        if prime:
            k=n
            while k%d==0:
                f[n][d]+=1
                k//=d
@cache
def coeff(i,p,j):
    if p==23:A=1;xi=0
    else:
        roots=sum((x*x*x-x-1)%p==0 for x in range(p))
        A=(roots-1 if i else 2*(roots!=1))
        xi=-1 if roots==1 else 1
    if j==0:return (1,1,2)
    if j==1:return (A,-A,A)
    a,_,t=coeff(i,p,j-1)
    b,_,u=coeff(i,p,j-2)
    return (A*a-xi*b,xi if j==2 else 0,A*t-xi*u)
def row(i,k):
    return [prod(coeff(i,p,j)[k] for p,j in ff.items()) for ff in f]
def measure(i,R,y):
    a,mu,trace=[row(i,k) for k in range(3)]
    rough=[prod(p**j for p,j in ff.items() if p>y) for ff in f]
    rng=Random(85013)
    labels=[rng.randrange(-5,6) for n in range(N+1)]
    exact=Counter()
    def add(n,w,r,direct=False):
        if not i:exact[n,0]+=w
        for p,j in f[r].items():
            exact[n,p]+=w*(1 if direct else j)
    for d in range(1,N+1):
        if R*rough[d]<N:continue
        for r in range(1,N//d+1):
            assert r<=R
            add(d*r,labels[rough[d]]*mu[d]*a[r],r)
    cost=sum(abs(x) for x in exact.values())
    for n in range(1,N+1):
        t=rough[n];s=n//t
        if len(f[s])>=2:
            assert all(exact[n,p]==0 for p in [0,*f[n]])
        for v in div[t]:
            c=t//v
            if c*R<N:continue
            w=-labels[c]*mu[c]*a[v]
            if s==1:add(n,w,v)
            elif len(f[s])==1:
                p=next(iter(f[s]))
                exact[n,p]+=w*trace[s]
    assert not any(exact.values())
    return dict(i=i,R=R,y=y,Z=N,absolute_integer_cost=cost)
print(json.dumps([measure(i,R,y) for i in (0,1) for R,y in ((20,20),(25,5),(80,6),(100,10),(64,64),(101,23))],indent=2))
