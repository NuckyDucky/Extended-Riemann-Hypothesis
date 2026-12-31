"""Exact impulse-transfer checks using actual turn primes; no contour assumptions."""
from fractions import Fraction as Q
from math import prod, factorial, isqrt
from functools import cache
import json,hashlib,pathlib
H=256
def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def turn(n):
    return any(2*x*x+x*y+3*y*y==n
               for x in range(-isqrt(2*n),isqrt(2*n)+1)
               for y in range(-isqrt(2*n),isqrt(2*n)+1))
P=[p for p in range(H+1,2*H) if prime(p) and turn(p)][:10]
def switch(n):
    # These point checks need only the switch sample values.
    return Q(max(0,min(H,2*H-n)),H)
U=Q(7*H,10)
counts=0
for a in [2,-1]:
    @cache
    def raw(S):
        if not S:return Q(1)
        N=prod(S)
        x=U*N
        assert x>H
        choices=[1,*S]
        t=Q()
        for d in choices:
            for m in choices:
                if (d==m) or N%(d*m):continue
                r=tuple(p for p in S if p not in (d,m))
                t+=(-a if d>1 else 1)*(a if m>1 else 1)*(
                    switch(d*m)-(d*H<=x)*switch(m))*raw(r)
        return t
    for mask in range(2**len(P)):
        S=tuple(p for k,p in enumerate(P) if mask>>k&1)
        assert raw(S)==factorial(len(S))*(-a)**len(S)*prod(map(switch,S))
        counts+=1
print(json.dumps(dict(H=H,base=str(U),turns=P,checks=counts,sha=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest())))
