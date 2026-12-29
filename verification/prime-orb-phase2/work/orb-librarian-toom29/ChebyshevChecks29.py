"""Exact integer regressions for the scaled Chebyshev scalar expansion."""
from collections import Counter
from math import comb, isqrt
from time import perf_counter
import json


def basis(k,z):
    a = [1,z,z*z-2*k*k]
    while len(a)<=k:
        a.append(z*a[-1]-k*k*a[-2])
    return a


def explicit(k,z,j):
    # Trace polynomial coefficients via two binomial sums.
    return sum((comb(j-i,i)+(comb(j-i-1,i-1) if i else 0)) *
               (-k*k)**i * z**(j-2*i) for i in range(j//2+1))


def digits(x,A):
    y = abs(x)
    out = []
    for v in reversed(A):
        q,y = divmod(y,v)
        out.append(-q if x<0 else q)
    assert y==0
    return out[::-1]


def dot(c,a):
    return sum(u*v for u,v in zip(c,a))


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    start = perf_counter()
    count,rows = Counter(),[]
    for a in range(2,8):
        d = 2**a
        k = d-1
        envelope = [1]+[2*k**j for j in range(1,k+1)]
        assert sum(envelope)<3*k**k
        nodes = []
        for z in range(-2*k,2*k+1):
            w = basis(k,z)
            u,v = 0,1
            for j in range(1,k+1):
                assert w[j]**2+(4*k*k-z*z)*v*v==4*k**(2*j)
                assert abs(w[j])<=envelope[j]
                u,v = v,z*v-k*k*u
            if z in (-2*k,-1,0,1,2*k):
                assert w[k]==explicit(k,z,k)
            nodes.append(w)
            count['nodes'] += 1
        base = 1 << ((isqrt(2*k**3-1)).bit_length())
        def good(b):
            return b**d//2 < (b+1)*basis(k,b)[-1]
        # First valid integer radix above the entire failing prefix.
        first = next(b for b in range(2*k,base+1) if good(b))
        assert not good(first-1)
        for b in sorted({2*k,2*d,first-1,first,base//2,base,base*2,base*8}):
            if b<2*k:
                continue
            A = basis(k,b)
            count['radices'] += 1
            assert all(A[j]==explicit(k,b,j) for j in range(1,k+1))
            for j in range(1,k+1):
                assert 0<A[j]<=b*A[j-1]
                if j>=2:
                    assert A[j]>=b**j-j*k*k*b**(j-2)
            if b*b>=2*k**3:
                assert 2*A[-1]>=b**k and good(b)
            if k>=7 and 9*b*b>=16*k**3:
                assert 2*A[-1]>=b**k
            worst = b**d//2
            top = worst//A[-1]
            cutoff = (b+1)*A[-1]
            assert digits(cutoff-1,A)[-1]==b
            assert digits(cutoff,A)[-1]==b+1
            if not good(b):
                assert cutoff<=worst
                count['failing_radices'] += 1
            # Every positive digit attains its envelope together at +2k.
            assert dot(digits(worst,A),nodes[-1])==dot(digits(worst,A),envelope)
            if b==2*d:
                assert A[-1]>=(d+isqrt(2*d-1))**k
                if d>=8:
                    assert dot(digits(worst,A),nodes[-1])>3*b*k**k
                rows.append(dict(d=d,B=b,top=top,first_integer=first,
                                 standard=base,first_failure=str(cutoff) if d<=8 and cutoff<=worst else None))
            if b&(b-1):
                continue
            m = b.bit_length()-1
            for r in sorted({0,1,d//2,d-2,d-1}):
                s = (m-1)*d+r
                cap = 2**s
                assert cap<=worst and 2**(s//d+1)==b
                choices = {0,1,cap,cap-1,b-1,b,b+1,cutoff-1,cutoff}
                for j in (1,k//2,k):
                    choices.update(A[j]+i for i in (-1,0,1))
                for x in sorted(y for n in choices if 0<=n<=cap for y in {n,-n}):
                    c = digits(x,A)
                    assert dot(c,A)==x
                    assert all(abs(t)<b for t in c[:-1])
                    assert (abs(c[-1])<=b)==(abs(x)<cutoff)
                    limit = max(b,top)
                    assert dot(list(map(abs,c)),envelope)<3*limit*k**k
                    if b*b>=2*k**3:
                        assert limit==b
                    count['signed_inputs'] += 1
                    if abs(x)==cap and r==d-1:
                        for node in nodes:
                            assert abs(dot(c,node))<3*limit*k**k
                            count['endpoint_node_pairs'] += 1
    print(json.dumps(dict(counts=count,rows=rows,seconds=round(perf_counter()-start,4))))


if __name__=='__main__':
    main()
