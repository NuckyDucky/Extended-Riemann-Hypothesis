"""Independent exact valuation tests and small integer shell checks."""
import json
from math import isqrt,prod
from collections import Counter

def factor(n):
    fs=Counter()
    p=2
    while p*p<=n:
        while n%p==0:
            fs[p]+=1
            n//=p
        p+=1 if p==2 else 2
    if n>1: fs[n]+=1
    return fs

def chi(a):
    return {1:1,0:0,22:-1}[pow(a,11,23)]
def M(n): return (1<<n)-1
def v(a,p):
    assert a>0
    j=0
    while a%p==0:
        j+=1
        a//=p
    return j
def ord2(p):
    j=1
    while pow(2,j,p)!=1:j+=1
    return j
def divs(d): return [e for e in range(1,d+1) if d%e==0]
def check_fork(d,p):
    f=ord2(p)
    vs=sum(v(M(e),p) for e in divs(d))
    assert chi(p)==-1 and vs%2==1
    assert (f==d and v(M(d),p)%2==1 and p>d) or (d==p*f and p>f and M(f)%p==0)
    return dict(d=d,p=p,f=f,productValuation=vs,originalValuation=v(M(d),p))
def small():
    out=[]
    for d in range(1,41):
        if max(factor(d).values(),default=0)>1: continue
        ds=divs(d)
        if chi(M(d))!=-1 or any(chi(M(e))!=1 for e in ds[:-1]): continue
        fs=Counter()
        for e in ds: fs.update(factor(M(e)))
        assert prod(p**a for p,a in fs.items())==prod(M(e) for e in ds)
        witnesses=[check_fork(d,p) for p,k in fs.items() if chi(p)==-1 and k%2==1]
        assert witnesses
        out+=witnesses
    return out
def shells():
    lim=100000
    r=isqrt(2*lim)
    rep=set()
    for x in range(-r,r+1):
        for y in range(-r,r+1):
            for a in (x*x+x*y+6*y*y,2*x*x+x*y+3*y*y):
                if 0<a<=lim:rep.add(a)
    for a in rep:
        assert all(chi(p)!=-1 or j%2==0 for p,j in factor(a).items())
    return dict(limit=lim,represented=len(rep))
def lift():
    total=forced=repeated=0
    for p in range(3,1000,2):
        if factor(p)!=Counter({p:1}):continue
        f=ord2(p)
        for d in range(f,1001,f):
            vd=v(M(d),p)
            assert vd>0
            for q in range(1,129):
                vn=v(M(d*q),p)
                total+=1
                assert vn==vd+v(q,p)
                if vd%2 and vn%2==0:
                    assert (d*q)%(p*d)==0 and v(q,p)%2
                    forced+=1
                    repeated+=int(d%p==0)
    # Test p | d with v_p(M_d) odd and v_p(M_n) even.
    p=7;d=3*7**2;n=d*7
    assert v(M(d),p)==3 and v(M(n),p)==4 and n%(p*d)==0
    return dict(total=total,forced=forced,repeated=repeated)
assert factor(1399)==Counter({1399:1})
print(json.dumps(dict(small=small(),exception=check_fork(233*1399,1399),shells=shells(),lift=lift()),indent=2))
