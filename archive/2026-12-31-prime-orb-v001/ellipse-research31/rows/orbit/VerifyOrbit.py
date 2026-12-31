"""Independent exponent masks via modular powers, direct forms and prefix counts."""
import json
from math import isqrt
squares={x*x%23 for x in range(23)}
def failure(n):
    if n%11:
        return n%11 in {3,4,6,9,10}
    a=n//11
    while not a%23:
        a//=23
    return a%23 in squares
def modular(n):
    # Increase the modulus until it exposes the first nonzero 23-adic digit.
    q=23
    while True:
        t=pow(2,n,q)-1
        if t:
            assert t%(q//23)==0
            return (t//(q//23)) not in squares
        q*=23

def counts(n):
    t=2**n-1
    a=b=0
    for y in range(-isqrt(8*t//23),isqrt(8*t//23)+1):
        for f in (4,8):
            d=f*t-23*y*y
            if d<0: continue
            r=isqrt(d)
            if r*r!=d: continue
            for w in {r,-r}:
                if (w-y)%(f//2): continue
                x=(w-y)//(f//2)
                if f==4:
                    assert x*x+x*y+6*y*y==t
                    a+=1
                else:
                    assert 2*x*x+x*y+3*y*y==t
                    b+=1
    return (a,b)

N=1000000
bad=0
peak=0
first=None
examples=[]
for n in range(1,N+1):
    h=failure(n)
    assert h==modular(n)
    bad+=h
    assert n<=2*bad+2
    if n-2*bad>peak:
        peak=n-2*bad
        first=n
    if n<=32:
        a,b=counts(n)
        assert not h or a==b==0
        examples.append(dict(n=n,A=a,B=b,obstructed=h))
for k in range(4):
    d=11*23**k
    assert all(failure(n)!=failure(d-n) for n in range(1,d))
for k in range(16):
    for m in range(1,47):
        if m%23:
            assert modular(11*23**k*m)==(m%23 in squares)
print(json.dumps(dict(prefixes=N,obstructed=bad,peak_deficit=peak,first=first,cycle_levels=4,lift_levels=16,direct=examples),indent=2))
