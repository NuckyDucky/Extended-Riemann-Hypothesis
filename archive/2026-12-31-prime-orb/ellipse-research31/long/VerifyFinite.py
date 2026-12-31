"""Exact finite dyadic recursion. Small scales probe algebra rather than the asymptotic error."""
import json,hashlib,pathlib
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from VerifyDelay import inverse,sieve
from Verify import ellipse

@lru_cache(None)
def cdf(x):
    if x<=0:return F(0)
    if x>=1:return F(1)
    r=6
    return (2*r+1)*comb(2*r,r)*sum((-1)**j*comb(r,j)*x**(j+r+1)/F(j+r+1) for j in range(r+1))

@lru_cache(None)
def W(x):
    return 4*(cdf(4*x-1)-cdf(4*x-2))

@lru_cache(None)
def chi(x):
    return 1-cdf(x-1)

def trial(a,mu,lam,Z,H):
    # λ(p^j) uses the actual logarithmic-derivative trace times a synthetic
    # integer in place of log p, leaving the finite recurrence rational.
    c=[1,-2,1]
    @lru_cache(None)
    def g(x):
        return sum(lam[k]*W(k/x) for k in range(1,int(x)+1))/x
    def K(x,v):
        return sum(a[m]*sum(c[j]*chi(2**j*v*m*x)*g(1/(2**j*m*x))/(m*x) for j in range(3))
                   for m in range(1,2*H))
    def discrepancy(x,child):
        val=F()
        for d in range(1,2*H):
            if not mu[d]:continue
            for m in range(1,2*H):
                if not a[m]:continue
                for j in range(3):
                    arg=F(2**j*m,H)
                    coeff=chi(d*arg)-(chi(arg) if d<=x/H else 0)
                    if not coeff:continue
                    y=x/(2**j*d*m)
                    assert y<max(H,x/H)
                    val+=F(c[j]*mu[d]*a[m],d*m)*coeff*child(y)
        return val
    values=[]
    @lru_cache(None)
    def recurse(x):
        assert F(Z)/x==int(F(Z)/x)
        if x<=H:return g(x)
        d2=g(x)-2*g(x/2)+g(x/4)
        # Independently expand the omitted whole rows.
        omitted=sum(mu[d]*K(F(d)/x,x/(H*d))/x for d in range(1,2*H) if d<=x/H)
        assert discrepancy(x,g)+omitted==d2
        values.append(abs(omitted))
        return 2*recurse(x/2)-recurse(x/4)+discrepancy(x,recurse)
    computed=recurse(F(Z))
    # Direct exact equality after adding all local defects telescopically.
    @lru_cache(None)
    def verified(x):
        if x<=H:return g(x)
        res=2*verified(x/2)-verified(x/4)+discrepancy(x,verified)
        corrected=res+sum(mu[d]*K(F(d)/x,x/(H*d))/x for d in range(1,2*H) if d<=x/H)
        assert corrected==g(x)
        return corrected
    assert verified(F(Z))==g(F(Z))
    return dict(Z=Z,H=H,exact_step_checks=len(values),states=recurse.cache_info().currsize,
        normalized_computed=float(computed),normalized_actual=float(g(F(Z))),
        normalized_absolute_error=float(abs(computed-g(F(Z)))),max_single_step_defect=float(max(values)))

def main():
    n=1000
    a,m=ellipse(n)
    fact=sieve(n)
    runs=[]
    for name,ar in [('signed',a),('mass',m)]:
        mu=inverse(ar)
        lam=[0]*(n+1)
        for d in range(2,n+1):
            if len(fact[d])!=1:continue
            p,k=next(iter(fact[d].items()))
            lam[d]=(ar[d]-(m[p]-1)*(ar[d//(p*p)] if k>=2 else 0))*(3+p%11)
        for Z,H in [(13,8),(37,8),(64,8),(120,8),(241,12),(480,16),(720,20)]:
            runs.append(dict(row=name,**trial(ar,mu,lam,Z,H)))
    print(json.dumps(dict(sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
        exact_step_checks=sum(r['exact_step_checks'] for r in runs),runs=runs,
        scope='True ellipse and inverse tables. Rational synthetic prime logs and r=6 beta windows. H deliberately tiny. Exact defect identities, no evidence for the uniform contour estimate.'),indent=2))

if __name__=='__main__':main()
