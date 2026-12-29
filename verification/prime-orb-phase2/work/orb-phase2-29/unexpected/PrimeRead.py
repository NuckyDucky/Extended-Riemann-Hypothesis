"""Exact finite pulse comparisons and separate numerical sanity checks."""
from decimal import Decimal as D, localcontext
from fractions import Fraction
from math import isqrt, sin, pi
from random import Random


def prime(n):
    return n >= 2 and all(n % q for q in range(2,isqrt(n)+1))


def words():
    t,r = 2**20,5
    words = {}
    for u in range(1,2**r):
        p = next(z for z in range(t//(u+1)+1,t//u+1) if prime(z))
        assert p*p > t
        bits = tuple((t//(2**j*p)) % 2 for j in range(r))
        assert sum(2**j*x for j,x in enumerate(bits)) == u
        words[u] = (p,bits)
    P = [words[1<<j][0] for j in range(r)]
    p,v = words[2**r-1]
    assert v == tuple(sum(words[1<<k][1][j] for k in range(r)) for j in range(r))
    print("Exact 5-bit carry counts coincide for",P,"and",[p],":",v)
    err = max(abs(sum((2 if 2*m<r+1 else 1)*sin(pi*m*sum(bits)/(r+1))**2
                  for m in range(1,(r+1)//2+1))*2/(r+1)-1) for p,bits in words.values())
    assert err < 1e-13
    print("Rotation sum, all 31 words, floating maximum error",err)
    for p,_ in words.values():
        y = sum(Fraction((2**j//p)%2,2**j) for j in range(1,30))
        assert y == Fraction(2**29//p,2**29)
        assert 0 <= 1-p*y < Fraction(p,2**29)
    print("Exact reciprocal truncations for all 31 words passed")


def transport():
    # Direct interval comparisons at 4 random integer endpoints.
    rng = Random(4532)
    count = jumps = bads = 0
    A,N = 200,140000
    for _ in range(10000):
        x = rng.randint(32000,N)
        y = x+1
        E = [rng.randint(1,N) for _ in range(4)]
        if _ % 10 == 0:
            E[0] = x
        primes = [p for p in range((x+3*A-1)//(3*A),x//(2*A)+1) if prime(p)]
        assert N*(y-x)*x < 4*A**2*y
        good = set(primes)
        for t in E:
            bad = {p for p in primes if any(k%p for k in range(t*p//y+1,t*p//x+1))}
            assert len(bad)<=1
            good -= bad
            bads += len(bad)
        assert good
        for p in good:
            for t in E:
                d = (t//x)%2 - (t//y)%2
                assert d == (t*p//x)%2 - (t*p//y)%2
                jumps += bool(d)
                count += 1
    print("Exact coordinate transfers",count,"nonzero jumps",jumps,"excluded denominators",bads)


def tilt():
    # Scale w-c by a so G has variance T. This tests the interpolation
    # formula and extrapolation at ideal spacing a/100, not mesh rounding.
    with localcontext() as ctx:
        ctx.prec = 260
        a = D(1)/16000000
        T = 64
        x = D(11)
        def g(w):
            return (-(x-w)**2/(2*T)).exp()
        vscaled = a*T
        for step in [D("0.01"), D("-0.01")]:
            nodes = [k*step for k in range(T)]
            L = []
            for k,y in enumerate(nodes):
                coef = D(1)
                for j,z in enumerate(nodes):
                    if k!=j:
                        coef *= (vscaled-z)/(y-z)
                L.append(coef)
            y = sum(g(z)*w for z,w in zip(nodes,L))
            err = abs(y*(a*a*T/2).exp()-(a*x).exp()*g(0))
            assert err < D("1e-85")
            print("Tilt interpolation at scaled spacing",step,"absolute error",format(err,".4E"))


if __name__ == "__main__":
    words()
    transport()
    tilt()
