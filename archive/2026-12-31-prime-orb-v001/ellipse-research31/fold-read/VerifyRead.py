"""Exact fixed-population and prime-power test, using the actual forms."""
from math import comb, prod
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json
import sys
path=Path(__file__)
sys.path.insert(0,str(path.parent.parent/'fold'))
from Verify import count, N, factors, divs

def entries(mass):
    a=count(mass)
    b=[0]*(N+1)
    lam=[Counter() for _ in range(N+1)]
    for n in range(1,N+1):
        b[n]=int(n==1)-sum(b[d]*a[n//d] for d in divs[n][:-1])
        for d in divs[n]:
            for p,k in factors[n//d].items():
                lam[n][p] += b[d]*a[n//d]*k
    return a,b,lam

def tests():
    m,a=entries(True),entries(False)
    active=[]
    for n in range(1,N+1):
        expected=Counter()
        if len(factors[n])==1:
            p,k=next(iter(factors[n].items()))
            if a[0][p]==-1 and k%3:
                expected[p]=3
                active.append(n)
        for p in factors[n]:
            assert m[2][n][p]-a[2][n][p]==expected[p]
    c=0
    for z in [0,2,23,37]:
        pop=[sum(1 for p,v in f.items() if p>z and v==1) for f in factors]
        for row,b,lam in [m,a]:
            for n in range(1,N+1):
                h=len(factors[n])
                R=prod(row[p]*row[p**(e-1)] for p,e in factors[n].items()) if all(p>z for p in factors[n]) else 0
                actual=Counter()
                for d in divs[n]:
                    actual[pop[d]] += b[d]*row[n//d]
                for k in range(h+2):
                    assert actual[k]==(-1)**k*comb(h,k)*R
                    c += 1
    return dict(N=N,turn_prime_power_tests=N,nonzero=len(active),first=active[:20],
                population_tests=c,inputs_sha256=sha256((path.parent.parent/'fold'/'Verify.py').read_bytes()).hexdigest(),
                script_sha256=sha256(path.read_bytes()).hexdigest())

if __name__=='__main__':
    result=tests()
    path.with_name('Result.json').write_text(json.dumps(result,indent=2)+"\n")
    print(result)
