"""Exact finite check. Each dictionary entry is a coefficient of log(q).
The cutoff in window(y) uses that sample's own y. No logarithm is rounded.
"""
from fractions import Fraction as Q
from math import isqrt
import json
from pathlib import Path

def prime(q):
    return q > 1 and all(q % k for k in range(2, isqrt(q)+1))

def roots(p):
    return [x for x in range(p) if (x**3-x-1) % p == 0]

def paint(p):
    return 0 if p == 23 else 1 - len(roots(p))

def tent(x):
    return max(0, min(x-Q(1,2),1-x/2))

def window(y):
    bound = int(2*y)
    return {q:paint(q)*tent(y/q) for q in range(2,bound+1) if prime(q)}

def sample(t):
    l,c,r=[window(t+k) for k in [-Q(1,2),0,Q(1,2)]]
    result={q:(l.get(q,0)+r.get(q,0))*Q(1,2)-c.get(q,0) for q in l.keys() | c.keys() | r.keys()}
    return {q:v for q,v in result.items() if v}

def check(p):
    t=[Q(p,2),Q(p),Q(2*p)]
    outputs=[sample(x) for x in t]
    expected=[{p:Q(k*paint(p),8*p)} if paint(p) else {} for k in (2,-3,1)]
    assert outputs==expected,(p,outputs,expected)
    return dict(prime=p,roots=roots(p),mark=paint(p),positions=list(map(str,t)),
                coefficients=[{k:str(v) for k,v in w.items()} for w in outputs])

if __name__ == "__main__":
    rows=[check(p) for p in range(2,128) if prime(p)]
    dest=Path(__file__).with_name("ResidueChecks.json")
    dest.write_text(json.dumps(rows,indent=2)+"\n",encoding='utf-8')
    print('checked',len(rows),'primes and',3*len(rows),'sample positions')
    for d in rows:
        if d['prime'] in (23,47,59,71): print(d)
