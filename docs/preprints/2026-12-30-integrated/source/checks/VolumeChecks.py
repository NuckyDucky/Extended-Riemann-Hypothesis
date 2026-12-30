"""Exact coefficient tests and numerical (non-interval) comparisons. Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import isqrt, log, sqrt, fsum, lcm
from collections import Counter
from pathlib import Path
import json
def primes(n):
    s=bytearray([1])*(n+1)
    for i in range(2,isqrt(n)+1):
        if s[i]:s[i*i::i]=bytes((n-i*i)//i+1)
    return [p for p in range(2,n+1) if s[p] and p!=23]
def mark(p):return 1-sum((r**3-r-1)%p==0 for r in range(p))
def phi(k):return F(2,k)-F(4,3*k*k)
def weight(p):return (p-1)*log(p)/p**2

def checks(a=29,d=122):
    active=[p for p in primes(d-1) if a<2*p]
    picks=[p for p in active if a<=p and 2*p<=d]
    assert picks==[29,31,37,41,43,47,53,59,61]
    known={p:mark(p) for p in active if p not in picks}
    knots=sorted({k for p in active for k in [max(a,p),min(d,2*p)]})
    parts=list(zip(knots,knots[1:]))
    on={p:[i for i,(l,r) in enumerate(parts) if p<=l<2*p] for p in active}
    dq=[phi(l)-phi(r) for l,r in parts]
    dc=[2*(1/sqrt(l)-1/sqrt(r)) for l,r in parts]
    dw=list(map(float,dq))
    den=lcm(*(f.denominator for f in dq))
    sums=[int(f*den) for f in dq]
    assert all(F(i,den)==q for i,q in zip(sums,dq))
    decode={};radical={}
    for p in picks:
        assert sum(dq[i] for i in on[p])==F(p-1,p**2)
        assert den%(p*p)==0 and den%(p**3)!=0
        assert parts[on[p][0]][0]==p and parts[on[p][-1]][1]==2*p
        assert [n for n in range(p,2*p+1) if n%p==0 and isqrt(n//p)**2==n//p]==[p]
        radical[p]=[(i,int(parts[i][0]==p)-int(parts[i][1]==p)) for i in on[p]]
        decode[p]={k%p:m for m,options in [(0,[0]),(1,[3,-3,5,-5]),(-2,[6,-6,10,-10])] for k in options}
        assert len(decode[p])==9
    recs=[];seen=Counter();zero=0
    for tags in product((-2,0,1),repeat=len(picks)):
        num=[1]*len(parts);divisor=[1]*len(parts)
        for p,m in (known | dict(zip(picks,tags))).items():
            if m:
                z=num if m==1 else divisor
                mul=p if m==1 else p*p
                for i in on[p]:z[i]*=mul
        s=[int(n>b)-int(n<b) for n,b in zip(num,divisor)]
        zero+=s.count(0)
        score=[abs(log(n/b)) for n,b in zip(num,divisor)]
        weighted=fsum(x*y for x,y in zip(score,dw))
        ordinary=fsum(x*y for x,y in zip(score,dc))
        turn=3*fsum(weight(p) for p,m in zip(picks,tags) if m==1)
        recs.append((ordinary,weighted,turn,tags))
        for p,m in zip(picks,tags):
            path=on[p]
            r=m*sum(s[i]*sgn for i,sgn in radical[p])
            assert {0:0,1:1,2:-2}[abs(r)]==m
            numerator=m*sum(s[i]*sums[i] for i in path)
            residue=(3*numerator*pow(den//(p*p),-1,p))%p
            assert residue==(m*(-4*s[path[0]]+s[path[-1]]))%p
            assert decode[p][residue]==m
            seen[m]+=1
    def close_case(which):
        pairs=sorted(recs,key=lambda row:row[which])
        seq=min(((b[which]-a[which],a,b) for a,b in zip(pairs,pairs[1:]) if abs(b[2]-a[2])>.15),key=lambda t:t[0])
        def show(row):return dict(ordinary=row[0],weighted=row[1],turn=row[2],marks=row[3])
        return dict(distance=seq[0],lhs=show(seq[1]),rhs=show(seq[2]))
    return dict(interval=[a,d],changed=picks,other_fixed=known,profiles=len(recs),
        coefficient_checks_per_kind=sum(seen.values()),by_mark=dict(seen),zero_segments=zero,
        ordinary_close=close_case(0),weighted_close=close_case(1))

def cancellation(x):
    pp=[p for p in primes(2*x) if x<p<=2*x]
    updates=Counter(); total=[]
    for j,p in enumerate(pp):
        m=(1,-2,1)[j%3]
        updates[p]+=m*log(p)
        updates[2*p]-=m*log(p)
        if m==1:total.append(3*weight(p))
    knots=sorted({x,4*x,*updates.keys()})
    z=0.; u=[]; v=[]
    for l,r in zip(knots,knots[1:]):
        z+=updates[l]
        u.append(2*abs(z)*(1/sqrt(l)-1/sqrt(r)))
        v.append(abs(z)*float(phi(l)-phi(r)))
    assert fsum(u)<=2*log(2*x)/sqrt(x)
    assert fsum(v)<=3*log(2*x)/x
    return dict(x=x,primes=len(pp),volume=fsum(u),reweighted=fsum(v),turn=fsum(total))

if __name__=='__main__':
    results={'description':'Formal marks only. No claim of alternative Frobenius data for the fixed field.',
             'exact_and_rounded':checks(),'cancelling_triples':[cancellation(x) for x in [100,1000,10000,100000,1000000]]}
    out=json.dumps(results,indent=2)
    (Path(__file__).resolve().parent/'VolumeChecks.json').write_text(out+'\n',encoding='utf-8')
    print(out)
