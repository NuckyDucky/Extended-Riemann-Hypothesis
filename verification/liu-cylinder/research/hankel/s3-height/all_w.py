"""Certified local coefficients of the completed zeta function for the S3 field."""
from math import factorial, isqrt
from flint import acb, arb, arb_series, ctx
from finite_w import data, local, pivots, primes, stencil
import argparse


def eta_coefficients(M):
    # Euler's pentagonal theorem, including 0. Both signs of the index are needed.
    l = isqrt(M)+1
    e = [(i*(3*i-1)//2, 1 if i % 2 == 0 else -1) for i in range(-l, l+1)]
    a = [0]*(M+1)
    for i, x in e:
        for j, y in e:
            r = 1+i+23*j
            if r <= M:
                a[r] += x*y
    # Rebuild the same coefficients independently from local Artin factors.
    artin = [0]+[1]*M
    for p in primes(M):
        f, _ = local(p)
        b, c = 1, 0
        tr, det = (1, 0) if p == 23 else {1: (2, 1), 2: (0, -1), 3: (-1, 1)}[f]
        r = p
        while r <= M:
            b, c = tr*b-det*c, b
            for k in range(1, M//r+1):
                if k % p:
                    artin[r*k] *= b
            r *= p
    if a != artin:
        raise ArithmeticError("Artin and pentagonal coefficients differ")
    return [(k, v) for k, v in enumerate(a) if v]


def eta_series(length, N, M):
    """Enclose the first coefficients at z=0 by a unit-circle sum and Cauchy bounds."""
    if N < length or N % 2 or M < 23:
        raise ValueError("require an even N >= length and M >= 23")
    scale = 2*arb.pi()/arb(23).sqrt()
    terms = [(acb(scale*k), b) for k, b in eta_coefficients(M)]
    A = [arb(0) for _ in range(length)]
    # The two conjugate nodes give the same real part in the inverse DFT.
    for j in range(N//2+1):
        z = (acb(2*j)/N).exp_pi_i()
        s = arb(1)/2 + (arb(9)/4-z).sqrt()
        value = acb(0)
        for v, b in terms:
            y = v**s
            value += b*(v.gamma_upper(s)/y + v.gamma_upper(1-s)*y/v)
        w = z.conjugate()
        term = value if j in (0, N//2) else 2*value
        for k in range(length):
            A[k] += term.real
            term *= w
    R = 1024
    tail = 10*arb(-M-1).exp()/(1-arb(-1).exp())
    alias = arb(4*factorial(32))/(R**N-1)
    return arb_series([a/N+arb(0, tail+alias/R**k) for k, a in enumerate(A)], length)


def coefficients(d, N, M, expose=None):
    length = 2*d+6
    u, _ = data(d)
    s = 2-u
    L = (-s*arb(23).log()).exp()*sum(
        (1 if pow(r, 11, 23) == 1 else -1)*s.zeta(arb(r)/23) for r in range(1, 23))
    f = eta_series(length, N, M)
    if not (f[0] > 0 and L[0] > 0):
        raise ArithmeticError("constant not positive")
    t = (arb(23).sqrt()/(2*arb.pi())).log()*s + s.lgamma()
    zeta = s.zeta()
    log_W = t+zeta.log()+L.log()+2*f.log()
    c = -log_W.derivative()
    if expose is not None:
        theta0 = (s*(s-1))*(-s/2*arb.pi().log()).exp()*(s/2).gamma()*zeta
        theta1 = ((s+1)/2*(arb(23)/arb.pi()).log()).exp()*((s+1)/2).gamma()*L
        expose.extend((theta0, theta1, f))
    if c.prec < 2*d+4:
        raise ArithmeticError("series too short")
    return c


def check(d, N, M, bits):
    ctx.prec, ctx.cap = bits, 2*d+6
    print(f"degree={d} N={N} M={M} bits={bits}", flush=True)
    c = coefficients(d, N, M)
    a = arb(9)/4
    z = [a**k*c[k] for k in range(2*d+4)]
    leading = [z[k+2]-z[k+3] for k in range(2*d+1)]
    form = stencil(c, 2*d+1)
    print("c0", c[0].str(28), "c1", c[1].str(28), flush=True)
    for name, seq in [("F", form), ("leading", leading)]:
        print(name, "minimum precision in sequence",
              min(x.rel_accuracy_bits() for x in seq), flush=True)
        p = pivots(seq, d+1)
        print(name, "positive pivots", len(p), "last", p[-1].str(16), flush=True)
    return c


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=12)
    parser.add_argument("--nodes", type=int, default=80)
    parser.add_argument("--terms", type=int, default=360)
    parser.add_argument("--bits", type=int, default=512)
    args = parser.parse_args()
    check(args.degree, args.nodes, args.terms, args.bits)
