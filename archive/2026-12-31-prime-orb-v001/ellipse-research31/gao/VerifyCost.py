"""Exact finite checks for the projection upper bound in Obstruction.md."""
from fractions import Fraction as F
from math import prod
from hashlib import sha256
from pathlib import Path
import json


def test(N,R,K):
    qs = list(range(R))+[N-1]
    xs = [F(q,N-1) for q in qs]
    a = F(N,N-1)
    bs = [1/prod(x-y for y in xs if y != x) for x in xs]
    us = [-prod((-a-y)/(x-y) for y in xs[:-1] if x != y) for x in xs[:-1]]+[F(0)]
    C = 2*a**K + sum(map(abs,us))
    cs = [u+C*b for u,b in zip(us,bs)]
    norm = sum(map(abs,cs))
    assert norm >= a**(K if K%2 else K-1)
    assert norm <= a**K*(sum(map(abs,us))+(2+sum(map(abs,us)))*sum(map(abs,bs)))
    for h in range(K+1):
        num = (-N)**h + sum(c*q**h for c,q in zip(cs,qs))
        assert (num == 0 if h<R else num >= a**K*(N-1)**h)
    return K+1


if __name__ == "__main__":
    path = Path(__file__)
    counts = [test(n,r,k) for r in range(1,13) for n in sorted({r+1,2*r,16*r})
              for k in [r,2*r,64,129]]
    report = dict(sha256=sha256(path.read_bytes()).hexdigest(),parameter_sets=len(counts),
                  coefficient_tests=sum(counts),R="1..12",N="R+1, 2R, 16R",K="R, 2R, 64, 129")
    path.with_name("Cost.json").write_text(json.dumps(report,indent=2)+"\n")
    print(report)
