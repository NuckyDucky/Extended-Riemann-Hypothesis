"""Exact population checks for the sharp threshold of Obstruction (5)."""
from math import prod
from fractions import Fraction as F
from pathlib import Path
import json
from hashlib import sha256

def lagrange(X,x,t):
    return prod((t-y)/(x-y) for y in X if y != x)

def check(N,R,K):
    assert K >= 2*N-1
    e, o = (R+1)//2, R//2
    a = F(N,N-1)
    E = [F(j*j) for j in range(e)]
    even = [-lagrange(E,x,F(N*N)) for x in E]+[0]*(N-e)
    J = list(range(1,o+1))+[N-1]
    O = [F(j,N-1)**2 for j in J]
    u = [a*lagrange(O[:-1],x,a*a) for x in O[:-1]]+[F(0)]
    b = [F(1)/prod(x-y for y in O if y!=x) for x in O]
    C = 2*a**K+sum(map(abs,u))
    odd = {j:F(N-1,j)*(ui+C*bi) for j,ui,bi in zip(J,u,b)}
    c = {0:even[0]}
    for j in range(1,N):
        for sgn in [1,-1]:
            c[sgn*j] = F(even[j]+sgn*odd.get(j,0),2)
    for k in range(K+1):
        v = (-N)**k+sum(w*j**k for j,w in c.items())
        assert (v == 0 if k<R else v > 0)
    return K+1

def impossible(N):
    xs = [F(j*j) for j in range(1,N)]
    c = [N*lagrange(xs,x,F(N*N)) for x in xs]
    diffs = [-N**(2*k+1)+sum(w*x**k for x,w in zip(xs,c)) for k in range(N)]
    assert all(u==0 for u in diffs[:-1])
    assert diffs[-1]==-N*prod(N*N-x for x in xs) < 0

if __name__ == "__main__":
    path = Path(__file__)
    for N in range(2,41):
        impossible(N)
    valid = [check(N,R,K) for N in range(2,15) for R in range(1,2*N-2)
             for K in [2*N-1,64,125]]
    report = dict(sha256=sha256(path.read_bytes()).hexdigest(),upper_projections=len(valid),
                  coefficients_checked=sum(valid),N="2..14",R="1..2N-3",K="2N-1, 64, 125",
                  impossible_R_2N_minus_2="2..40 for N")
    path.with_name('SignedCost.json').write_text(json.dumps(report,indent=2)+"\n")
    print(report)
