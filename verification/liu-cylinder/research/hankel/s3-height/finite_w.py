"""Enclose the finite prime-ideal Hankel forms for the splitting field of X^3-X-1."""
from math import isqrt
from flint import arb, arb_series, ctx
import argparse


def primes(stop):
    sieve = bytearray(b"\1") * (stop+1)
    for p in range(2, isqrt(stop)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((stop-p*p)//p+1)
    return [p for p in range(2, stop+1) if sieve[p]]


def local(p):
    """Return residue degree f and the product f * number of primes above p."""
    if p == 23:
        return 1, 3
    if p != 2 and pow(-23, (p-1)//2, p) != 1:
        return 2, 6
    # Square and multiply X in the quotient X^3=X+1.
    a, b, c = 1, 0, 0
    for digit in bin(p)[2:]:
        t, s = 2*b*c, c*c
        a, b, c = (a*a+t) % p, (2*a*b+t+s) % p, (b*b+2*a*c+s) % p
        if digit == '1':
            a, b, c = c, (a+c) % p, b
    return (1 if (a, b, c) == (0, 1, 0) else 3), 6


def check_local(P):
    for p in P:
        if p > 2000:
            break
        count = sum((u**3-u-1) % p == 0 for u in range(p))
        expected = (1, 3) if p == 23 else ({0: 3, 1: 2, 3: 1}[count], 6)
        if local(p) != expected:
            raise ArithmeticError((p, count, local(p)))


def data(n):
    z = arb_series([0, 1], 2*n+6)
    u = arb(3)/2 - (arb(9)/4-z).sqrt()
    s = 2-u
    gamma = (arb(23).log()*3/2 - 3*(2*arb.pi()).log())*s + 3*s.lgamma()
    return u, -gamma.derivative()


def stencil(c, length):
    return [c[k] - 25*c[k+1]/4 + 13*c[k+2] - 9*c[k+3] for k in range(length)]


def pivots(m, n, shift=0):
    """Interval LDL^T via Schur complements of successive leading pivots."""
    A = [[m[i+j] + (shift if i == j else 0) for j in range(n)] for i in range(n)]
    result = []
    for k in range(n):
        x = A[k][k]
        result.append(x)
        if not x > 0:
            raise ArithmeticError(f"nonpositive or unresolved pivot {k} at size {n}: {x}")
        for i in range(k+1, n):
            a = A[i][k]/x
            for j in range(k+1, i+1):
                A[i][j] -= a*A[j][k]
    return result


def cutoff(n):
    t = arb(2*n).exp().floor().unique_fmpz()
    if t is None:
        raise ArithmeticError("unresolved exponential cutoff")
    return int(t)


def check(nmax=8, precision=192):
    if not 1 <= nmax <= 9:
        raise ValueError("choose 1 through 9 for the in-memory sieve")
    ctx.prec, ctx.cap = precision, 2*nmax+6
    cut = [cutoff(n) for n in range(nmax+1)]
    buckets = [[arb(0) for _ in range(2*nmax+4)] for _ in cut]
    types = [[0]*4 for _ in cut]
    P = primes(cut[-1])
    check_local(P)
    for p in P:
        f, mult = local(p)
        h = p**f
        if h > cut[-1]:
            continue
        y = arb(p).log()
        r, k, n = h, f, 1
        while r <= cut[-1]:
            while cut[n] < r:
                n += 1
            types[n][0 if p == 23 else f] += 1
            t = k*y
            mu = mult*y/(r*r)
            for j in range(len(buckets[n])):
                buckets[n][j] += mu
                mu = mu*t/(j+1)
            r *= h
            k += f

    print("n | norm limit | terms by type (23,split,swap,turn) | smallest shifted pivot")
    print("0 | 1 | (0,0,0,0) | zero row")
    M = [arb(0) for _ in buckets[0]]
    counts = [0]*4
    for n in range(1, nmax+1):
        M = [a+b for a, b in zip(M, buckets[n])]
        counts = [a+b for a, b in zip(counts, types[n])]
        u, gamma = data(n)
        prime = arb_series(M)(u)/(3-2*u)
        if min(gamma.prec, prime.prec) < 2*n+4:
            raise ArithmeticError("short prime or gamma series")
        m = stencil(gamma-prime, 2*n+1)
        shift = arb(1)/((n+1)*n*n)
        diagonal = pivots(m, n+1, shift)
        minimum = min(x.lower() for x in diagonal)
        print(n, cut[n], tuple(counts), minimum.str(10), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-stage", type=int, default=8)
    parser.add_argument("--bits", type=int, default=192)
    args = parser.parse_args()
    check(args.max_stage, args.bits)
