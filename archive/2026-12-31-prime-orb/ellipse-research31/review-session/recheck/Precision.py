"""Certified pointwise sensitivity and finite error estimates, using python-flint.
Arguments: one working precision (decimal digits). See Precision.md for proofs.
No input from the reported determinant error tables.  Reuses GridBalls' root
bracketing only.  Geometric powers are stored as balls with arbitrary exponents.
"""
import sys, json, hashlib
from pathlib import Path
from functools import lru_cache
from math import prod
from flint import arb, acb, ctx
assert __debug__
here = Path(__file__).resolve().parent
source = here.parents[2]/"hex-final31"
sys.path.insert(0,str(source))
import GridBalls as gb
R = 5
U = gb.roots + [gb.root(6)]
Z = [(-2*acb(0,1)*x.log()).exp() for x in U]
a = [1/abs(x).sqrt() for x in U]
w = [abs(z) for z in Z]
assert all(w[k] > w[k+1] > 1 for k in range(R+1))
def lprod(r,i,v,maj):
    if maj:
        return prod(((v+w[j])/abs(Z[i]-Z[j]) for j in range(r) if i!=j),start=arb(1))
    return prod((abs(v-Z[j])/abs(Z[i]-Z[j]) for j in range(r) if i!=j),start=arb(1))
def shape(r):
    exact = [[lprod(r,i,Z[k],False)**2 for k in range(r,R+1)] for i in range(r)]
    major = [[lprod(r,i,w[k],True)**2 for k in range(R+2)] for i in range(r)]
    return exact,major
shapes = [shape(r) for r in range(6)]
@lru_cache(maxsize=60)
def pair(r,m):
    assert m>=100 and 0<=r<=5
    if not r: return arb(0),arb(0)
    ex,maj=shapes[r]
    amps=[a[k]*w[k]**m for k in range(R+1)]
    tail=(100+3*(R+1))*(m+2*r)*w[R+1]**m
    clean=noise=arb(0)
    for i in range(r):
        pure = sum(amps[k]*ex[i][k-r] for k in range(r,R+1))
        rem = tail*maj[i][R+1]
        clean += (pure+rem)/amps[i]
        noise += (sum(amps[k]*maj[i][k] for k in range(R+1))+rem)/amps[i]
    return clean,noise
def cert(n,N,d):
    eps=arb(10)**(-d) if d is not None else arb(0)
    B=arb(0)
    for r in (n+1,n):
        for m in (N,N+1):
            s,c=pair(r,m)
            t=s+eps*c
            if not t<1: return None
            B-=(-t).log1p()
    if not B<arb.pi()-2: return None
    return abs(U[n])*(B/2).expm1()
def last(n,N):
    T=N+2*n+1
    vec=[a[k]*w[k]**T for k in range(R+1)]
    res=(100+3*(R+1))*(T+2)*w[R+1]**T
    slack=sum(vec[1:])+res
    f=vec[0]+arb(0,slack.abs_upper())
    P=prod((abs(Z[n]-Z[j])**2 for j in range(n)),start=arb(1))
    # Relative shift displacement |ΔZ/Z_exact| per relative last-sample error.
    # Here Z_exact denotes the noiseless finite ratio, not its limiting value.
    # H_n(N+1)/H_{n+1}(N+1) is the exact relative cofactor.
    s0=pair(n,N+1)[0]
    s1=pair(n+1,N+1)[0]
    assert s0<1 and s1<1
    B=-(-s0).log1p()-(-s1).log1p()
    return f/(P*a[n]*w[n]**(N+1))*(-B).exp().union(B.exp())
def describe(t):
    if t is None: return None
    return t.str(9)
def assured(x):
    if x is None: return None
    k=int((-(x.log()/arb(10).log())).lower().floor().unique_fmpz())
    assert x<arb(10)**(-k)
    return k
tests=[]
for n,N,d in [(0,100,16),(1,100,40),(1,200,40),(1,200,80),(2,400,160),(3,600,320),(4,800,320)]:
    c=last(n,N); v=c*arb(10)**(-d); e=cert(n,N,d)
    tests.append(dict(n=n,N=N,d=d,clean_bias_upper=describe(cert(n,N,None)),
        relative_last_gain=describe(c),relative_last_radius=describe(v),
        can_zero_ratio_with_last=bool(v>1),cannot_zero_ratio_with_last=bool(v<1),
        upper=describe(e),below_ten_to_minus=assured(e)))
# Go beyond the parameter grid for the second root. A finite search is not an
# optimality proof for arbitrary estimators or unpublished parameter ranges.
sweep=[]
for N in range(100,226):
    c=last(1,N); v=c*arb(10)**(-40); e=cert(1,N,40)
    sweep.append(dict(N=N,log_gain=describe(c.log()/arb(10).log()),upper=describe(e),
                      can_zero_ratio_with_last=bool(v>1),cannot_zero_ratio_with_last=bool(v<1),
                      below_ten_to_minus=assured(e)))
    assert v<1 or v>1
valid=[N for N in range(100,226) if cert(1,N,40) is not None]
opt=min(valid,key=lambda k:float(cert(1,k,40)))
assert all(k==opt or cert(1,opt,40)<cert(1,k,40) for k in valid)
first=next((j["N"] for j in sweep if j["can_zero_ratio_with_last"]),None)
if first is not None:
    assert all(x["can_zero_ratio_with_last"]==(x["N"]>=first) for x in sweep)
# Numeric comparison of independently bounded coefficients at two heights.
fixed=[]
for n in range(5):
    fixed.append(dict(n=n,relative_decimal_cost_per_height=describe((w[0]/w[n]).log()/arb(10).log()) if n else "0",
          absolute_decimal_decay_per_height=describe(w[n].log()/arb(10).log()),
          spectral_gap=describe((w[n]/w[n+1]).log())))
print(json.dumps(dict(working_digits=ctx.dps,flint=__import__('flint').__version__,
    script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    gridballs_sha256=hashlib.sha256((source/'GridBalls.py').read_bytes()).hexdigest(),
    tests=tests,exponents=fixed,sweep_summary=dict(least_certified_upper_at=opt,upper=describe(cert(1,opt,40)),
    first_zeroable_N=first),sweep=sweep),indent=2))
