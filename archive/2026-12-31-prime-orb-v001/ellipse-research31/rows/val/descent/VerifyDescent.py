"""Independent divisibility and descent checks without factorizing the large witness."""
from math import gcd,isqrt
import json
D=7883576248112389199
def M(n): return (1<<n)-1
def chi(x): return {0:0,1:1,22:-1}[pow(x,11,23)]
def prime(n): return n>1 and all(n%j for j in range(2,isqrt(n)+1))
assert M(979)%D==0 and gcd(D,M(979)//D)==1 and gcd(D,89)==1
assert D%23==19 and chi(D)==-1
w=[]
for p,d in [(89,11),(5,4),(11,10)]:
    assert prime(p) and chi(p)==-1 and M(d)%p==0 and M(d)%(p*p)!=0
    w.append(dict(d=d,p=p,power=1))
inert=[p for p in range(2,10000) if prime(p) and chi(p)==-1 and p!=89]
for l in inert:
    s,rem=divmod(M(11*l),M(11))
    assert not rem and s%23==l%23 and gcd(s,M(11))==1
print(json.dumps(dict(witness=D,remainder=M(979)%D,cofactor_gcd=gcd(D,M(979)//D),
    residue=D%23,chi=chi(D),forcing=w,inert_primes_under_10000_excluding_89=len(inert)),indent=2))
