"""Exact independent witness checks using Lagrange polynomials."""
from fractions import Fraction as Q
from math import prod, factorial
import json

def prodpoly(x):
    a=[Q(1)]
    for y in x:
        a=[u*y+v for u,v in zip(a+[0],[0]+a)]
    return a

def lagrange(x,R):
    for j,t in enumerate(x):
        others=x[:j]+x[j+1:]
        yield -sum(prodpoly(others)[:R])/prod(y-t for y in others)

def P(R):
    return prod(1+Q(j,16*R) for j in range(R))

assert P(23)<2<P(24)
cases=0
for R in range(1,21):
    x=[Q(j,16*R) for j in range(2*R)]
    a=list(lagrange(x,R))
    assert sum(map(abs,a))<=Q((36*R)**(2*R-1),factorial(2*R-1))
    for k in range(4*R+1):
        w=1+sum(c*(-y)**k for c,y in zip(a,x))
        if k<2*R: assert w==int(k>=R)
        if k>=R: assert abs(w-1)<=Q(32,49)**R/8
        cases+=1
print(json.dumps(dict(cases=cases,P23=str(P(23)),P24=str(P(24)),decimal23=float(P(23)),decimal24=float(P(24)))))
