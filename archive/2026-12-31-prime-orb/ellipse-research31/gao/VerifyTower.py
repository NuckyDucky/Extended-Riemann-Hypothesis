"""Finite exact checks of Tower.md. These do not test a contour bound."""
from fractions import Fraction as F
from math import prod
from hashlib import sha256
from pathlib import Path
import json


def nodes(n, R):
    js = [0] + [n*(R+i)//(2*R) for i in range(1, R+1)]
    xs = [F(j,n) for j in js]
    assert len(set(xs)) == R+1 and xs[-1] == 1
    bs = [1/prod(x-y for y in xs if y != x) for x in xs]
    ell = [prod((-1-y)/(x-y) for y in xs[:-1] if x != y) for x in xs[:-1]]
    return js, xs, bs, ell


def tower(D, R, L, cutoff, small=False):
    N = (R+1)//2 if small else 16*R
    # Five independent labelled primes. An exponent vector encodes a monomial.
    degree = 5
    one = {(0,)*degree:F(1)}
    def euler(table, a, j, geometric):
        coeff = j*D
        for i in range(degree):
            new = table.copy()
            for mon, w in table.items():
                cap = (cutoff-sum(mon))//a
                if not geometric:
                    cap = min(cap,1)
                for k in range(1, cap+1):
                    v = list(mon)
                    v[i] += k*a
                    key = tuple(v)
                    new[key] = new.get(key,0)+w*coeff**k
            table = new
        return table
    total = {}
    def add(table, c=1):
        for mon, w in table.items():
            total[mon] = total.get(mon,0) + c*w
    def exterior(table, a, n, weights):
        for bits in range(1<<degree):
            h = bits.bit_count()
            if weights[h] == 0:
                continue
            assert weights[h] > 0 and h >= R
            shift = tuple(a*((bits>>i)&1) for i in range(degree))
            for mon, w in table.items():
                if sum(mon)+a*h <= cutoff:
                    key = tuple(u+v for u,v in zip(mon,shift))
                    total[key] = total.get(key,0)+w*weights[h]*(n*D)**h
    layers = [0]*L
    tests = 0
    def visit(l, C, alpha, n):
        nonlocal tests
        a = 2**l
        assert n>=(2 if small else 16)*R and D*n <= (D*N)**a
        if l == L:
            add(euler(C,a,-n,False),alpha)
            return
        layers[l] += 1
        js,xs,bs,ell = nodes(n,R)
        us = [-alpha*x for x in ell]+[F(0)]
        A = 1+abs(alpha)+sum(map(abs,us))
        rs = [u+A*b for u,b in zip(us,bs)]
        ws = []
        for h in range(46):
            w = alpha*(-1)**h + sum(r*x**h for r,x in zip(rs,xs))
            assert (w == 0 if h<R else 1<=w<=A*(1+bs[-1]))
            ws.append(w)
            tests += 1
        exterior(C,a,n,ws)
        add(C,-rs[0])
        for r,j in zip(rs[1:],js[1:]):
            if r:
                visit(l+1,euler(C,a,j,True),-r,D*j*j)
    C = euler(one,1,N,True)
    if small:
        js = list(range(N+1))
        xs = [F(j,N)**2 for j in js]
        bs = [1/prod(x-y for y in xs if y!=x) for x in xs]
    else:
        js,xs,bs,ell = nodes(N,R)
    ws = []
    layers[0] = 1
    for h in range(46):
        w = (1+(-1)**h)*sum(b*x**(h//2 if small else h) for b,x in zip(bs,xs))/bs[-1]
        assert (w == 0 if h<R or h%2 else 2/bs[-1]<=w<=2)
        ws.append(w)
        tests += 1
    exterior(C,1,N,ws)
    for j,b in zip(js[:-1],bs[:-1]):
        add(euler(C,1,j,False),-b/bs[-1])
        add(euler(C,1,-j,False),-b/bs[-1])
    visit(1,euler(C,1,N,True),F(-1),D*N*N)
    assert {k:v for k,v in total.items() if v} == one
    return dict(D=D,R=R,N=N,L=L,total_degree=cutoff,variables=degree,
                coefficient_tests=len(total),projection_tests=tests,layers=layers)


if __name__ == "__main__":
    path = Path(__file__)
    report = dict(script_sha256=sha256(path.read_bytes()).hexdigest(),
                  runs=[tower(*args) for args in [(6,1,3,10),(12,2,3,9),(36,3,3,8),(6,2,4,8),
                    (6,1,4,8,True),(6,2,4,8,True),(6,3,3,8,True),(66,4,3,8,True),(6,5,3,8,True),(6,2,1,8,True)]])
    path.with_name("TowerResult.json").write_text(json.dumps(report,indent=2)+"\n")
    print(report)
