"""Finite certificates for Mersenne divisor arguments. Python standard library."""
from math import gcd,isqrt,prod
from itertools import product,combinations_with_replacement
from hashlib import sha256
from pathlib import Path
import json
if not __debug__:raise RuntimeError("assertions required")
def chi(x):
    c=pow(x,11,23)
    return -1 if c==22 else c
def sign(a):
    assert a%11
    return chi(pow(2,a,23)-1)
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def force(a,p):
    assert prime(p) and chi(p)==-1 and pow(2,a,p)==1 and pow(2,a,p*p)!=1
    return [a,p,p%11,p%23,pow(2,a,p*p)]
forced=[force(a,p) for a,p in ((11,89),(10,11),(4,5),(3,7),(21,337),(7077,42463))]
# The Purdue Cunningham main tables, Table 2 minus at 979, supply D.
# Neither primality nor a complete factorization of M_979 is required.
D=7883576248112389199
M=(1<<979)-1
q,rem=divmod(M,D)
assert rem==0 and gcd(D,q)==gcd(D,11*89)==1 and chi(D)==-1 and D%23==19
certificate=dict(D=D,rem=rem,cofactor_gcd=gcd(D,q),excluded_gcd=gcd(D,11*89),residue=D%23,chi=chi(D))
G=[x for x in range(1,11) if sign(x)==1]
assert G==[1,2,5,7,8]
R=G[1:]
N={r:[x for x in range(1,11) if sign(r*x)!=sign(x)] for r in R}
obs={2:(7,21),5:(7*337,3*7*337),7:(3*42463,7*3*42463),8:(3,21)}
for r,(a,b) in obs.items():
    assert (3*7*337*42463)%b==b%a==0 and a%11 in N[r] and b%11 not in N[r]
# Check powers and arbitrary multiset products including the empty product.
def allowed(t,extra=1):
    A={1}
    for r in t:A=A|{a*r%11 for a in A}
    return all(sign(a)==sign(a*extra)==1 for a in A)
passing={str(k):[list(t) for t in combinations_with_replacement(R,k) if allowed(t)] for k in range(1,6)}
assert passing['4']==[[7,7,7,8]] and passing['5']==[]
assert [r for r in R if allowed([r],2)]==[8] and not allowed([8,8],2)
# Nontrivial witnesses for the 2-adic lifting of any odd unit at low precision.
for e in range(1,10):
    m=1<<e
    for a,b in ((1,6),(2,3)):
        vals={(a+x+b*x*x)%m if a==1 else (a*x*x+x+b)%m for x in range(0,m,2)}
        assert vals==set(range(1,m,2))
print(json.dumps(dict(result='PASS',forced_a_p_p11_p23_pow2modpsquare=forced,
    cunningham_check=certificate,N=N,upward_closure_contradictions=obs,allowed=passing,
    two_adic_bits_checked=9,script_sha256=sha256(Path(__file__).read_bytes()).hexdigest()),indent=2))

