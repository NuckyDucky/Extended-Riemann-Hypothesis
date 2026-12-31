"""Exact local obstruction and arithmetic counterchecks. Standard library only."""
from itertools import combinations_with_replacement as multisets, combinations
from math import prod,isqrt
from pathlib import Path
from hashlib import sha256
import json
if not __debug__:raise RuntimeError("no -O")
good={1,2,5,7,8}
bad={3,4,6,9,10}
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def chi(n):
    r=pow(n,11,23)
    return -1 if r==22 else r
def M(a,p=23):
    return (pow(2,a,p)-1)%p
assert [j for j in range(1,11) if chi(M(j))==1]==sorted(good)
assert [j for j in range(1,11) if chi(M(j))==-1]==sorted(bad)
def ok(a):
    return all(prod(b)%11 in good for k in range(1,len(a)+1) for b in combinations(a,k))
passing={n:[a for a in multisets(sorted(good-{1}),n) if ok(a)] for n in range(1,6)}
assert passing[4]==[(7,7,7,8)] and not passing[5]
# Both subcases are genuine. In the second p divides d and v_p(Phi_d)=1.
examples=[]
for f,p,d in [(17,131071,17),(233,1399,233*1399)]:
    assert prime(f) and prime(p) and f>11 and p>11
    assert f%11!=1 and p%11!=1 and d%11 in bad and chi(p)==-1
    assert d==f or {f%11,p%11}.issubset(good)
    assert M(f,p)==0 and M(f,p*p)!=0
    assert M(f*p,p*p)==0 and M(f*p,p**3)!=0
    if d!=f:
        assert M(p,p)!=0
        v=M(d)*pow(M(f)*M(p),-1,23)%23
    else:v=M(d)
    assert chi(v)==-1
    examples.append(dict(d=d,order=f,p=p,p_divides_d=(d%p==0),Phi_mod23=v))
# Test the exact four-prime saturation for a concrete exponent in the envelope.
a=[next(p for p in range(12,500) if p%11==8 and prime(p))]
a.extend([p for p in range(12,500) if p%11==7 and prime(p)][:3])
a.extend([p for p in range(12,500) if p%11==1 and prime(p)][:2])
assert len(a)==6 and len(set(a))==6
res={}
for j in range(len(a)+1):
    for b in combinations(a,j):
        d=prod(b)
        assert chi(M(d))==1
        res[d]=M(d)*pow(prod(x for i,x in res.items() if d%i==0),-1,23)%23
        assert chi(res[d])==1
assert len(res)==64
real=[1,-1,1,1,1,-1,-1,-1,1,-1,0]
assert all(sum(real[:j])>=0 for j in range(1,12))
assert all(pow(j,5,11)==real[j-1]%11 for j in range(1,12))
print(json.dumps(dict(result="PASS",passing=passing,witnesses=examples,skeleton=a,skeleton_product=prod(a),
 all_divisors_of_skeleton_checked=len(res),script_sha=sha256(Path(__file__).read_bytes()).hexdigest()),indent=2))

