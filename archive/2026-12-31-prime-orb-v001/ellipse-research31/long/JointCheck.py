"""Exact restricted coefficient checks and binary64 shell diagnostics for Joint."""
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod
import hashlib, json, pathlib
import numpy as np
from Defect import chi, forms, W
from Verify import ellipse
from VerifyDelay import sieve


def exact(d,m):
    H, N = 128, 12000
    P = (131,139,151)
    S = (d,13,29,31,41,47,59)
    a, mass = ellipse(2*H)
    fac = sieve(N)
    assert all(fac[p]=={p:1} and a[p]==-1 for p in P)
    assert all(fac[p]=={p:1} and mass[p]==2 for p in S[1:])
    small = [j for j in range(1,N+1) if all(p in S for p in fac[j])]
    om = {j:sum(fac[j].values()) for j in small}
    eps = {j:(-1)**(om[j]-fac[j].get(d,0)) for j in small}
    divisors = {j:[u for u in small if 1<u<2*H and j%u==0] for j in small}
    def weight(j):
        return max(0,min(1,Fraction(2*H-j,H)))
    def build(row):
        def coefficient(j):
            return weight(j)*sum(comb(m,k)*(-d)**k*row[j//(d**k)]
                              for k in range(m+1) if j%(d**k)==0)
        small_b = {j:coefficient(j) for j in small if j<2*H}
        @cache
        def direct(j,nu):
            n=j*prod(p**k for p,k in zip(P,nu))
            total = coefficient(n)*(om[j]+sum(nu)) if n<2*H else 0
            for u in divisors[j]:
                total -= small_b[u]*direct(j//u,nu)
            for i,p in enumerate(P):
                if nu[i]:
                    mu = list(nu)
                    mu[i]-=1
                    total -= coefficient(p)*direct(j,tuple(mu))
            return total
        @cache
        def inverse_power(j,r):
            if r==0:return int(j==1)
            return inverse_power(j,r-1)-sum(small_b[u]*eps[u]*inverse_power(j//u,r)
                                            for u in divisors[j])
        return direct, inverse_power
    e0,b0 = build(mass)
    e1,b1 = build(a)
    total=nonzero=0
    for nu in product(range(6),repeat=3):
        r=sum(nu)
        if not 1<=r<=5:continue
        common = (Fraction((-1)**(r+1)*factorial(r),r*prod(factorial(k) for k in nu))
                  *prod(weight(p)**k for p,k in zip(P,nu)))
        for j in small:
            lhs = eps[j]*(e0(j,nu)-e1(j,nu))
            rhs = common*(2**r*b0(j,r)-(-1)**r*b1(j,r))*(om[j]+r)
            assert lhs==rhs,(j,nu,lhs,rhs)
            total+=1
            nonzero+=int(lhs!=0)
    return dict(d=d,m=m,S=S,P=P,cofactors=len(small),max_cofactor=N,comparisons=total,nonzero=nonzero)


def root(values,ns):
    lo,hi=1.,4.
    for j in range(54):
        mid=(lo+hi)/2
        if np.dot(values,ns**(-mid))>1:lo=mid
        else:hi=mid
    return (lo+hi)/2


def experiment():
    Z=2**19
    ns=np.arange(Z+1,dtype=float)
    test=W(ns/Z)
    test/=test.sum()/Z
    logs=np.log(np.maximum(1,ns))
    ary=forms(Z).astype(float)
    b=ary[0].copy()
    b[::5]-=5*ary[0,:len(b[::5])]
    sigma=root(np.abs(b[2:]),ns[2:])
    sigma23=root(np.array([2.,2.]),np.array([2.,3.]))
    stats=[]
    for H in (32,128,512,2048):
        for d,m in ((2,2),(5,1)):
            base=ary[:,:2*H].copy()
            for k in range(1,m+1):
                view=base[:,::d**k]
                view+=comb(m,k)*(-d)**k*ary[:,:view.shape[1]]
            base*=chi(ns[:2*H]/H)
            def solve(b):
                rhs=np.zeros((2,Z+1))
                rhs[:,:2*H]=b*logs[:2*H]
                for j in range(1,Z//2+1):
                    if rhs[0,j]==0 and rhs[1,j]==0:continue
                    end=min(2*H,Z//j+1)
                    rhs[:,2*j:end*j:j]-=rhs[:,j:j+1]*b[:,2:end]
                return rhs
            rows=solve(base)
            delta=(rows[0]-rows[1])*test/Z
            item=dict(Z=Z,H=H,d=d,m=m,positive_over_Z=float(delta[delta>0].sum()),
                      negative_over_Z=float(-delta[delta<0].sum()),centered_over_Z=float(delta.sum()-1))
            if d==5:
                for j in range(5,2*H,5):
                    t=j
                    while t%5==0:
                        base[:,j]*=-1
                        t//=5
                base[:,2:]*=-1
                unsigned=solve(base)
                item['ordered_abs_over_Z']=float(np.dot(unsigned[1]-unsigned[0],test)/Z)
            stats.append(item)
    return dict(root_23=sigma23,root_slots_through_Z=sigma,results=stats)


if __name__=='__main__':
    print(json.dumps(dict(sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
        scope='Exact restricted logarithmic coefficients with Omega replacing log and rational linear taper. Binary64 shells use actual log and fixed Gevrey-2 switch at empirical cutoffs. Root for all slots is only a finite truncation. No asymptotic constants tested.',
        exact=[exact(2,2),exact(5,1)], experiment=experiment()),indent=2))
