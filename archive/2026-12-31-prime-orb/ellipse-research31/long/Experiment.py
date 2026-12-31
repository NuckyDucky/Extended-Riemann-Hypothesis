"""A small-scale floating-point experiment with the actual logarithmic derivative tables."""
import json, math, hashlib, pathlib
from Verify import ellipse
from VerifyDelay import inverse, sieve
from functools import lru_cache
from time import perf_counter

def bump(x):
    if not 0<x<1: return 0.0
    return math.exp(4-1/x-1/(1-x))

def chi(x):
    if x<=1:return 1.0
    if x>=2:return 0.0
    z=1/(x-1)-1/(2-x)
    if z>=0:return 1/(1+math.exp(-z))
    a=math.exp(z)
    return a/(1+a)

def test(row,mu,lam,H):
    Z=32*H
    norm=math.fsum(bump((i+.5)/65536) for i in range(65536))/131072
    W=[bump(2*i/Z-.5)/norm for i in range(Z+1)]
    switch=[chi(i/H) for i in range(2*H+1)]
    @lru_cache(None)
    def base(n):
        return n/Z*math.fsum(val*W[p*n] for p,val in lam if p*n<=Z) if n==1 else direct(n)
    def direct(n):
        vals=[]
        for p,val in lam:
            r=p*n
            if r>Z:break
            if 4*r>Z:vals.append(val*W[r])
        return n/Z*math.fsum(vals)
    @lru_cache(None)
    def dp(n):
        if n*H>=Z:return direct(n)
        vals=[]
        for j,c in enumerate([1,-2,1]):
            factor=1<<j
            for d in range(1,2*H//factor+1):
                if mu[d]==0:continue
                subtract=H*n*d<=Z
                bound=2*H//factor if subtract else 2*H//(factor*d)
                for m in range(1,bound+1):
                    if row[m]==0:continue
                    arg=factor*d*m
                    b=(switch[arg] if arg<2*H else 0)-(switch[factor*m] if subtract else 0)
                    if not b:continue
                    assert n*arg*H>=Z
                    vals.append(c*mu[d]*row[m]*b/(d*m)*dp(n*arg))
        return 2*dp(n*2)-dp(n*4)+math.fsum(vals)
    v=dp(1)
    return [base(1),v,dp.cache_info().currsize]

def run():
    start=perf_counter()
    n=32*4096
    a,m=ellipse(n)
    fact=sieve(n)
    inputs=[]
    for row in [m,a]:
        lam=[]
        for d in range(2,n+1):
            if len(fact[d])!=1:continue
            p,k=next(iter(fact[d].items()))
            coef=row[d]-(m[p]-1)*(row[d//(p*p)] if k>=2 else 0)
            if coef:lam.append((d,coef*math.log(p)))
        inputs.append((row,inverse(row),lam))
    results=[]
    for H in [64,128,256,512,1024,2048,4096]:
        vals=[test(*arg,H) for arg in inputs]
        coupled=[vals[0][i]-vals[1][i]-1 for i in [0,1]]
        results.append(dict(H=H,Z=32*H,normalized_actual=coupled[0],normalized_recurrence=coupled[1],
                abs_normalized_error=abs(coupled[0]-coupled[1]),
                max_row_error=max(abs(x-y) for x,y,_ in vals),states=[v[-1] for v in vals]))
    print(json.dumps(dict(sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
         scope="Original ellipse and logarithmic derivative tables, fixed Gevrey-2 bump support [1/4,3/4], numerical midpoint normalization, binary64. H chosen empirically, not by theorem. Recurrence uses indices ≤2H and the direct comparator uses indices ≤Z.",results=results,seconds=perf_counter()-start),indent=2))
if __name__=='__main__': run()
