"""Prove a dimension-free coefficient bound by extending a finite Hankel matrix."""
from math import factorial
from flint import arb, arb_poly, arb_series, ctx
from all_w import coefficients
from finite_w import pivots, stencil


def norm(p, R):
    total = arb(0)
    for k in reversed(range(len(p))):
        total = total*R+abs(p[k])
    return total


def logarithmic_bound(v, radius, B):
    """Weighted l1 bound for P'/P by polynomial division and a geometric series."""
    R = arb(radius)
    K = len(v)
    r = R/1024
    if not 1 < radius < 1024:
        raise ValueError("radius outside the disk")
    truncation = arb_poly(v)
    L = 4*K
    old = ctx.cap
    try:
        ctx.cap = L
        series = 1/arb_series(v, L)
    finally:
        ctx.cap = old
    if series.prec != L:
        raise ArithmeticError("short reciprocal")
    inv = arb_poly([series[k] for k in range(L)])
    tail = B*r**K/(1-r)
    tail_prime = tail/R*(K+r/(1-r))
    Q = norm(inv, R)
    error = norm(1-truncation*inv, R)+tail*Q
    if not error < 1:
        raise ArithmeticError(f"reciprocal failed at R={radius}, error={error.str(6)}")
    bound = (norm(truncation.derivative()*inv, R)+tail_prime*Q)/(1-error)
    return error, bound


def bound(d, c, factors, radius=10, verbose=True):
    K = 2*d+6
    if len(c) < K-1 or len(factors) != 3 or any(len(v) < K for v in factors):
        raise ValueError("incomplete input")
    R = arb(radius)
    B = [1+4104*factorial(16), 4*8**17*factorial(16), 4*factorial(32)]
    Y = arb(0)
    for i, (v, b, mult) in enumerate(zip(factors, B, (1, 1, 2))):
        err, w = logarithmic_bound(v[:K], radius, b)
        Y += mult*w
        if verbose:
            print("factor", i, "inverse error", err.str(6), "log norm", w.str(8))

    # The pole contributes zero after the four-term difference.
    a = stencil(c, 2*d+2)
    first = pivots(a, d+1)
    upper = pivots([a[j]-R*a[j+1] for j in range(2*d+1)], d+1)
    lower = pivots([a[j]+R*a[j+1] for j in range(2*d+1)], d+1)
    if verbose:
        print("last pivots", *(M[-1].str(9) for M in (first, upper, lower)))
    C = (1+9/(4*R))*(1+2/R)**2*Y+a[0]
    q = 1/R
    m = 2*d+2
    loss = C*q**m*(m+1+q/(1-q))/(1-q)
    if verbose:
        print("R", radius, "envelope", C.str(9), "loss", loss.str(9))
    return loss


def evaluate(d, N, M, bits):
    ctx.prec, ctx.cap = bits, 2*d+6
    factors = []
    c = coefficients(d, N, M, factors)
    return [c[k] for k in range(c.prec)], [[v[k] for k in range(v.prec)] for v in factors]
