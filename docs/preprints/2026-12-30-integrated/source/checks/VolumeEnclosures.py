"""Rational enclosures for the two close pairs. No transcendental calls.
1/sqrt(k) is enclosed by integer square root. log uses the atanh
series after reducing the argument by a power of two.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
import json
D=Path(__file__).resolve().parent

def plus(a,b):return a[0]+b[0],a[1]+b[1]
def scale(q,a):return (q*a[0],q*a[1]) if q>=0 else (q*a[1],q*a[0])
def diff(a,b):return plus(a,scale(-1,b))
def absolute(a):return a if a[0]>=0 else (scale(-1,a) if a[1]<=0 else (F(0),max(-a[0],a[1])))
def times(a,b):
    assert a[0]>=0 and b[0]>=0
    return a[0]*b[0],a[1]*b[1]
def bounds(a):
    assert a[1]>=a[0]>=0 and a[1]-a[0]<F(1,10**23)
    den=10**19
    def fmt(k):return f'{k//den}.{k%den:019d}'
    return [fmt((den*a[0])//1),fmt(-((-den*a[1])//1))]
def shortlog(x):
    assert 1<=x<=2
    z=(x-1)/(x+1);n=38
    low=2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
    return low,low+2*z**(2*n+1)/((2*n+1)*(1-z*z))
@lru_cache(None)
def logp(p):
    k=p.bit_length()-1
    return plus(scale(k,shortlog(F(2))),shortlog(F(p,2**k)))
@lru_cache(None)
def radius(k):
    den=10**34;l=isqrt(den**2//k)
    assert l*l*k<=den**2<(l+1)**2*k
    return F(l,den),F(l+1,den)
def phi(k):return F(2,k)-F(4,3*k*k)
def evaluate(picks,labels,a,d):
    u=v=t=(F(0),F(0))
    for k in range(a,d):
        value=(F(0),F(0))
        for p,m in labels.items():
            if p<=k<2*p:value=plus(value,scale(m,logp(p)))
        u=plus(u,times(absolute(value),scale(2,diff(radius(k),radius(k+1)))))
        v=plus(v,scale(phi(k)-phi(k+1),absolute(value)))
    for p in picks:
        if labels[p]==1:t=plus(t,scale(F(3*(p-1),p*p),logp(p)))
    return {'ordinary':u,'weighted':v,'turn':t}
def check():
    dat=json.loads((D/'VolumeChecks.json').read_text())['exact_and_rounded']
    a,d=dat['interval'];picks=dat['changed']
    fixed={int(p):m for p,m in dat['other_fixed'].items()}
    ps=[p for p in range(2,d) if a<2*p and p!=23 and all(p%j for j in range(2,p))]
    assert sorted(picks+list(fixed))==ps
    assert [p for p in ps if a<=p<=d//2]==picks
    assert all(m==1-sum((r**3-r-1)%p==0 for r in range(p)) for p,m in fixed.items())
    record={}
    for target in ['ordinary','weighted']:
        row=dat[target+'_close']
        sides=[]
        for side in ('lhs','rhs'):
            ms=row[side]['marks']
            assert len(ms)==len(picks) and set(ms)<={0,1,-2}
            sides.append(evaluate(picks,fixed | dict(zip(picks,ms)),a,d))
        gap={k:absolute(diff(sides[1][k],sides[0][k])) for k in sides[0]}
        if target=='ordinary':
            assert 0<gap[target][0]<=gap[target][1]<F(12,10**9) and gap['turn'][0]>F(3,4)
        else:
            assert 0<gap[target][0]<=gap[target][1]<F(254,10**12) and gap['turn'][0]>1
        record[target]=[{k:bounds(v) for k,v in it.items()} for it in sides+[gap]]
    return record
if __name__=='__main__':
    out=json.dumps(check(),indent=2)
    (D/'VolumeEnclosures.json').write_text(out+'\n',encoding='utf8')
    print(out)
