#!/usr/bin/env python3
"""Finite checks for the three readings. Run with Python 3.11+ and NumPy.
No tables of zeros, experimental fits or network access are used.
"""
from __future__ import annotations
import argparse
import itertools
import json
import math
from pathlib import Path

import numpy as np

exp, log, sqrt, fsum = math.exp, math.log, math.sqrt, math.fsum


def require(test, what):
    if not test:
        raise ValueError(what)


def check(x, y, desc, tol=4e-11):
    if not np.allclose(x, y, atol=tol, rtol=tol):
        raise ValueError((desc, x, y))


def primes_below(n):
    a = bytearray([1]) * n
    a[:2] = b'\0\0'
    for i in range(2, math.isqrt(n-1)+1):
        if a[i]:
            a[i*i::i] = bytes(1+(n-1-i*i)//i)
    return [p for p in range(n) if a[p]]


def mul(x, y, p):
    # x^3 = x+1, x^4 = x^2+x
    a, b, c = x
    u, v, w = y
    d, e = b*w+c*v, c*w
    return ((a*u+d) % p, (a*v+b*u+d+e) % p, (a*w+b*v+c*u+e) % p)


def tag(p):
    # I, T, C in the order used by PrimeOrb.ClassRows.
    if p == 23:
        raise ValueError("ramified place")
    if p != 2 and pow(-23, (p-1)//2, p) == p-1:
        return 1
    x = (0, 1, 0)
    z, v, m = (1, 0, 0), x, p
    while m:
        if m % 2:
            z = mul(z, v, p)
        v, m = mul(v, v, p), m//2
    return 0 if z == x else 2


def class_checks():
    elements = list(itertools.permutations(range(3)))
    def index(a):
        return {3: 0, 1: 1, 0: 2}[sum(i == x for i, x in enumerate(a))]
    def product(a, b):
        return tuple(a[i] for i in b)
    std = np.array([2., 0., -1.])
    sign = np.array([1., -1., 1.])
    matrices = []
    for i in range(3):
        B = [a for a in elements if index(a) == i]
        A = np.zeros((3, 3))
        for g in elements:
            r = np.bincount([index(product(g, a)) for a in B], minlength=3)/len(B)
            if sum(A[index(g)]):
                check(A[index(g)], r, "class well-defined")
            A[index(g)] = r
        check(A@std, std[i]*std/2, "standard character")
        check(A@sign, sign[i]*sign, "sign character")
        for n in range(9):
            power = np.linalg.matrix_power(A, n)
            check(power.sum(axis=1), np.ones(3), "stochastic")
            require(power.min() >= 0, "negative transition")
        matrices.append(A)
    M = matrices[1]
    ramified = (np.eye(3)+M)/2
    conductor = (np.eye(3)-M)/2
    require(np.all((conductor-np.diag(np.diag(conductor))) <= 0), "off-diagonal")
    check((ramified@std)[0], 1., "inertia on standard")
    check((ramified @ np.array([0., 0., .5]))[0], 0., "inertia on turn")
    return matrices


def tent(x, h):
    return 0. if abs(x) >= h else exp(-abs(x)/2)*(-math.expm1(abs(x)-h))


def slope(x, h):
    return 0. if abs(x) >= h else -math.copysign(
        (exp(-abs(x)/2)+exp(abs(x)/2-h))/2, x)


def pieces(x, h):
    if abs(x) >= 2*h:
        return
    lo, hi = max(-h, x-h), min(h, x+h)
    nodes = sorted({lo, hi} | {r for r in [0., x] if lo < r < hi})
    yield from zip(nodes, nodes[1:])


def conv(x, h):
    """Exact piecewise exponential antiderivatives, with float64 evaluation."""
    x = abs(x)
    parts = []
    for lo, hi in pieces(x, h):
        t = (lo+hi)/2
        a, b = math.copysign(.5, t), math.copysign(.5, x-t)
        for i, ci in [(-a, 1.), (a, -exp(-h))]:
            for j, cj in [(-b, 1.), (b, -exp(-h))]:
                z = i-j
                parts.append(ci*cj*exp(j*x+z*lo)*(
                    (hi-lo) if z == 0 else math.expm1(z*(hi-lo))/z))
    return fsum(parts)


def gram(x, h):
    # k - k'' as a distribution has three jump terms and a regular 3k/4.
    return .75*conv(x, h)+(1+exp(-h))*tent(x, h)-exp(-h/2)*(tent(x-h, h)+tent(x+h, h))


def quadrature(x, h):
    nodes, weights = np.polynomial.legendre.leggauss(24)
    out, dot = [], []
    for lo, hi in pieces(x, h):
        for node, w in zip(nodes, weights):
            r = (lo+hi+(hi-lo)*node)/2
            out.append((hi-lo)*w/2*tent(r, h)*tent(r-x, h))
            dot.append((hi-lo)*w/2*slope(r, h)*slope(r-x, h))
    return fsum(out), fsum(out+dot)


def kernel_checks():
    for h in (.01, .38, log(2.)):
        check(gram(0., h), 2.5*(1-exp(-2*h))-3*h*exp(-h), "diagonal")
        for u in (-2., -1.91, -.87, 0., .17, .5, 1., 1.25, 1.999, 2.):
            check((conv(h*u, h), gram(h*u, h)), quadrature(h*u, h), "quadrature")
    # Helminen and the oriented area have different parity under reversal.
    def probe(v):
        x, y = v
        return np.array([[x, y], [y, -x]])
    def det(a, b):
        return a[0]*b[1]-a[1]*b[0]
    def bracket(a, b):
        return probe(a)@probe(b)-probe(b)@probe(a)
    for a in ((0, 0), (1, 0), (3, -2), (-2, 7)):
        for b in ((0, 1), (2, 3), (-1, 4)):
            C, E = bracket(a, b), det(a, b)/2
            check(C[0, 1], 4*E, "commutator sign")
            check((C*C).sum(), 32*E*E, "commutator norm")
            check(C, -bracket(b, a), "orientation")
            unit = np.array([[0, 1], [-1, 0]])
            check(det(unit@a,unit@b)/2, E, "cube-root probe area")
            check(bracket(unit@a,unit@b), C, "cube-root probe commutator")
    root = np.array([[-.5, -sqrt(3)/2], [sqrt(3)/2, -.5]])
    check(bracket(root@(1., 0.), root@(0., 1.)), bracket((1., 0.), (0., 1.)), "extra 120-degree rotation")


def data(bound):
    primes = primes_below(bound)
    good = [p for p in primes if p != 23]
    tags = [tag(p) for p in good]
    for p, i in zip(good, tags):
        if p > 1000:
            break
        require(sum((x**3-x-1) % p == 0 for x in range(p)) == (3, 1, 0)[i],
                "small-prime cubic root count")
    ps = np.array(good, dtype=np.int64)
    raw = np.array(tags, dtype=np.int64)
    xs = np.log(ps)
    std = np.array([2., 0., -1.])[raw]
    signed = -std
    parity = np.array([1., -1., 1.])[raw]
    turn = np.array([0., 0., .5])[raw]
    check(6*turn, 1+parity+signed, "three rows on the same good primes")
    # Evaluate the exact half-open indicator at endpoints log(n/2^j)
    # via integer arithmetic, avoiding decisions based on rounded logs.
    sums = np.zeros(bound+2)
    sums[ps+1] = signed*xs
    np.cumsum(sums, out=sums)
    def paint(n):
        z = np.zeros(len(n))
        for j in range(bound.bit_length()):
            upper, lower = (n+(1<<j)-1) >> j, (n+(2<<j)-1) >> (j+1)
            half = np.sqrt(n/(1<<j))
            score = (sums[upper]-sums[lower])/half
            z += half*score
        return z
    recovered = paint(ps+1)-paint(ps)
    check(recovered, signed*xs, "signed cylinder inverse", 2e-10)
    return ps, raw, xs, np.column_stack((np.ones(len(ps)), parity, std,
                                         signed, turn, recovered/xs))


def local_checks(ps, xs):
    h = .01
    # Only the prime 5 can contribute to the rational entry with u=0, v=1.
    T = log(5.)-1.
    inds = np.flatnonzero(np.abs(xs-(T+1.)) < 2*h)
    require(ps[inds].tolist() == [5], "center must be T+u+v")
    p = int(ps[inds[0]])
    ordinary = log(p)/sqrt(p)*conv(log(p)-(T+1.), h)
    tilted = (1-1/p)*ordinary
    check(tilted/ordinary, .8, "differential tilt")
    require(not np.any(np.abs(xs-log(23)) < 2*h), "no good prime at 23")
    roots = [x for x in range(23) if (x**3-x-1) % 23 == 0]
    require(roots == [3, 10], "distinct roots at 23")
    count = sum((3*x*x-1) % 23 != 0 for x in roots)
    require(count == 1, "one simple root")
    theta = sqrt(2.)/4
    D = 2.
    def cubic(r):
        return (1-theta*r/3)/(D*(1-theta/3))
    check(cubic(count), 1/D, "intrinsic 23")
    check(cubic(count)-cubic(2), theta/(D*(3-theta)), "exceptional correction")
    return {"tilted_5_ratio": tilted/ordinary, "roots_23": roots,
            "simple_23": count, "intrinsic_23": cubic(count),
            "full_euler_23": cubic(2), "omitted_23": 0.}


def compression(ps, xs, coefs, h, T, j):
    A = [(m, d-m) for d in range(j) for m in range(d+1)]
    shift = lambda a: a[0]+sqrt(2.)*a[1]
    indices = [[(u[0]+v[0], u[1]+v[1]) for u in A] for v in A]
    centers = sorted({a for row in indices for a in row})
    require(len(centers) == j*(2*j-1), "number of centers")
    G = np.array([[gram(shift(u)-shift(v), h) for u in A] for v in A])
    eig, vec = np.linalg.eigh(G)
    require(eig[0] > 1e-9, "Gram matrix")
    inv = (vec/np.sqrt(eig))@vec.T
    chol = np.linalg.cholesky(G)
    check(inv@G@inv, np.eye(len(A)), "whitening")
    values, counts = {}, {}
    for a in centers:
        center = T+shift(a)
        lo, hi = np.searchsorted(xs, (center-2*h, center+2*h))
        counts[a] = int(hi-lo)
        P = ps[lo:hi]
        logs = xs[lo:hi]
        scale = np.array([conv(r-center, h) for r in logs])*logs/np.sqrt(P)
        require(scale.min(initial=0.) >= -1e-13, "negative convolution")
        raw = coefs[lo:hi]
        vec = np.array([fsum(scale*col) for col in raw.T])
        values[a] = vec
        check(6*vec[4], vec[0]+vec[1]+vec[3], "three-term compression")
        check(vec[5], vec[3], "recovered cylinder")
        tilted = fsum(scale*(1-1/P)*raw[:, 4])
        require(-1e-11 <= vec[4]-tilted <= exp(2*h-center)*vec[4]+1e-11,
                "turn tilt bound")
    M = np.array([[values[z] for z in row] for row in indices])
    def sv(k, use_chol=False):
        X = M[:, :, k]
        if use_chol:
            Y = np.linalg.solve(chol, np.linalg.solve(chol, X).T).T
        else:
            Y = inv@X@inv
        return np.linalg.svd(Y, compute_uv=False)
    check(sv(2), sv(3), "change of sign")
    check(sv(2), sv(5), "inverse cylinder map")
    check(sv(3, True), sv(3), "two whitenings")
    return {"T": T, "j": j, "dimension": len(A), "windows": len(centers),
            "center_indices": centers, "input_count": [counts[a] for a in centers],
            "raw_signed": [values[a][3] for a in centers],
            "gram_condition": float(eig[-1]/eig[0]), "singular_signed": sv(3).tolist(),
            "singular_turn": sv(4).tolist()}


def compute():
    tables = class_checks()
    kernel_checks()
    h = .38
    limit = math.ceil(exp(6+4*sqrt(2.)+2*h))+1
    ps, tags, xs, data_by_p = data(limit)
    result = {"h": h, "exclusive_bound": limit, "good_primes": len(ps),
              "class_counts_ITC": np.bincount(tags, minlength=3).tolist(),
              "rows_ITC": [m.tolist() for m in tables],
              "special": local_checks(ps, xs),
              "checks": [compression(ps, xs, data_by_p, h, T, j)
                         for T in (4., 6.) for j in range(1, 4)]}
    return json.loads(json.dumps(result))


def compare(a, b):
    if isinstance(a, dict):
        require(a.keys() == b.keys(), "keys")
        for k in a:
            compare(a[k], b[k])
    elif isinstance(a, list):
        require(len(a) == len(b), "lengths")
        for x, y in zip(a, b):
            compare(x, y)
    elif isinstance(a, float):
        check(a, b, "fixture", 1e-9)
    else:
        require(a == b, "value mismatch")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--print", action="store_true", help="write the computed fixture to stdout")
    args = p.parse_args()
    result = compute()
    if args.print:
        print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))
    else:
        compare(result, json.loads(Path(__file__).with_name("WindowTest.json").read_text()))
        print("PASS", result["good_primes"], "good primes,", len(result["checks"]),
              "compressions, class averages, inertia, kernels, signs and cylinder inversion")
