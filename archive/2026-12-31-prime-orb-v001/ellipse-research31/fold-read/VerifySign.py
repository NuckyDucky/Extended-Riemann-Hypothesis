"""Exact integer checks for the paired bracket and squarefree formulas."""
from VerifyRead import entries, factors, N, divs
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json
from math import prod, comb

def local(row,n):
    return prod(row[p]*row[p**(e-1)] for p,e in factors[n].items())

def test():
    a,b,L=entries(True)
    c,d,H=entries(False)
    counts=Counter()
    endpoints=[]
    for n in range(2,N+1):
        for u in divs[n]:
            q=n//u
            if len(factors[q])!=1:
                continue
            p=next(iter(factors[q]))
            mass=local(a,u)*L[q][p]
            diff=mass-local(c,u)*H[q][p]
            assert mass>=0 and diff>=0
            counts['paired_brackets'] += 1
            if diff:
                assert 3*mass <= 4*diff <= 6*mass
                counts['active'] += 1
                t=sum(c[p]==-1 for p in factors[u])
                assert 2**t*abs(mass-diff)<=mass
                if 3*mass==4*diff:
                    counts['lower_equality'] += 1
                if 6*mass==4*diff:
                    counts['upper_equality'] += 1
                if p==31 and q==31 and u in (1,31):
                    endpoints.append(dict(u=u,q=q,mass=mass,contrast=diff))
        for z in (23,37):
            h=len(factors[n])
            small=[p for p in factors[n] if p<=z]
            kval=lambda r: sum(1 for p,e in factors[r].items() if p>z and e==1)
            for j in range(h+1):
                for p in factors[n]:
                    v=sum((b[r]*a[n//r]-d[r]*c[n//r])*factors[n//r].get(p,0)
                          for r in divs[n] if kval(r)==j)
                    assert (-1)**j*v>=0
                    counts['fixed_population_signs'] += 1
                    if all(e==1 for e in factors[n].values()):
                        expected=0
                        if not small or small==[p]:
                            mass=prod(a[r] for r in factors[n])
                            signed=prod(c[r] for r in factors[n])
                            expected=(-1)**j*comb(h-1,j)*(mass-signed)
                        assert v==expected
                        counts['squarefree_formula'] += 1
    return dict(limit=N,counts=counts,endpoints=endpoints)

if __name__=='__main__':
    path=Path(__file__)
    result=test()
    result['sha256']=sha256(path.read_bytes()).hexdigest()
    path.with_name('SignResult.json').write_text(json.dumps(result,indent=2)+"\n")
    print(result)
