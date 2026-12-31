"""Exact whole-norm folds from direct ordered signed enumeration.
Logarithms live in the free Q vector space of prime-log symbols."""
from pathlib import Path
from math import isqrt, prod
from hashlib import sha256
from collections import Counter
import json

N = 6000
def count(is_mass):
    A,B = ([0]*(N+1) for _ in range(2))
    # (2x+y)^2+23 y^2=4Q0, (4x+y)^2+23 y^2=8Q1.
    M = 2*isqrt(N)+2
    for x in range(-M,M+1):
        for y in range(-M,M+1):
            f,g = x*x+x*y+6*y*y, 2*x*x+x*y+3*y*y
            if 0<f<=N:
                A[f] += 1
            if 0<g<=N:
                B[g] += 1
    row = [a+(2 if is_mass else -1)*b for a,b in zip(A,B)]
    assert not any(t%2 for t in row)
    return [t//2 for t in row]

factors = [{} for _ in range(N+1)]
divs = [[] for _ in range(N+1)]
for d in range(1,N+1):
    prime = d>1 and not factors[d]
    for n in range(d,N+1,d):
        divs[n].append(d)
        if prime:
            k = n
            e = 0
            while k%d == 0:
                k //= d
                e += 1
            factors[n][d] = e

def check(mass,zs=(0,2,23,37),xs=(-3,-1,0,1,2)):
    a = count(mass)
    mu = [0]*(N+1)
    lam = [Counter() for _ in range(N+1)]
    for n in range(1,N+1):
        mu[n] = int(n == 1) - sum(mu[d]*a[n//d] for d in divs[n][:-1])
        for d in divs[n]:
            for p,v in factors[n//d].items():
                lam[n][p] += mu[d]*a[n//d]*v
        assert len(factors[n])==1 or not any(lam[n].values())
    for z in zs:
        k = [sum(1 for p,e in fac.items() if z<p and e==1) for fac in factors]
        R = [int(all(z<p for p in fac))*prod(a[p]*a[p**(e-1)]
                 for p,e in fac.items()) for fac in factors]
        for x in xs+(None,):
            if x is None:
                u = [2*b if t>0 and t%2 == 0 else 0 for b,t in zip(mu,k)]
                folded = [0 if not f else r*(2**len(f)-2) for r,f in zip(R,factors)]
            else:
                u = [b*x**t for b,t in zip(mu,k)]
                folded = [r*(1-x)**len(f) for r,f in zip(R,factors)]
            for n in range(1,N+1):
                assert folded[n]==sum(u[d]*a[n//d] for d in divs[n])
                for p in factors[n]:
                    assert sum(u[d]*a[n//d]*factors[n//d].get(p,0)
                               for d in divs[n]) == sum(folded[d]*lam[n//d][p] for d in divs[n])
    return N*len(zs)*(len(xs)+1)

if __name__=='__main__':
    path=Path(__file__)
    total=check(True)+check(False)
    result=dict(script_sha256=sha256(path.read_bytes()).hexdigest(), N=N, z=[0,2,23,37],
        x=[-3,-1,0,1,2,"twice positive even"], rows=["mass","signed"],
        coefficient_checks=total, log_vector_checks=total,
        log_coordinates=sum(map(len,factors))*total//N)
    path.with_name('Result.json').write_text(json.dumps(result,indent=2)+"\n")
    print(result)
