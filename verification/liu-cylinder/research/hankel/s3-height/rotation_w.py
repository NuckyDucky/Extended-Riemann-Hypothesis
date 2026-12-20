"""Finite differences and rotation readings in W. See ../Rotation.md."""
from math import comb
from flint import arb, arb_series, ctx
from finite_w import primes, local, check_local


def check_zero(x, label):
    if not (x.contains(0) and abs(x) < arb("1e-65")):
        raise ArithmeticError((label, x))


def energy(a):
    d = len(a)-1
    B = [sum((-1)**r*comb(j, r)*a[d-j+r] for r in range(j+1)) for j in range(d+1)]
    direct = sum(comb(2*d, 2*j)*v*v for j, v in enumerate(B))
    # Evaluating Q_j and collecting coefficients is independent of B.
    rows = [[1], [-1, 2]]
    while len(rows) <= d:
        u, v = rows[-2:]
        w = [0]*(len(v)+1)
        for j, x in enumerate(v):
            w[j] -= 2*x
            w[j+1] += 4*x
        for j, x in enumerate(u):
            w[j] -= x
        rows.append(w)
    rotations = [sum(c*x for c, x in zip(row, a)) for row in rows[:d+1]]
    rotated = sum(comb(2*d, d+j)*rotations[abs(j)]**2 for j in range(-d, d+1))/4**d
    check_zero(direct-rotated, "rotation")
    return direct, B, rotations


def moments(n, P):
    T = n*arb(2).log()
    r2 = T/4
    R = r2.sqrt()
    d = int((r2*r2).floor().unique_fmpz())
    ctx.cap = d+3
    Z = arb_series([0, 1])
    x = r2*(1-Z)
    root = x.sqrt()
    s = root+arb(1)/2
    u = R-root
    # u has constant coefficient exactly zero, including for irrational R.
    u = arb_series([0]+[u[k] for k in range(1, d+3)])
    log_gamma = (3*arb(23).log()/2-3*(2*arb.pi()).log())*s+3*s.lgamma()
    g = 1/(x-arb(1)/4)-log_gamma.derivative()/r2
    M = [arb(0) for _ in range(d+1)]
    direct = arb_series([0])
    counts = [0]*4
    for p in P:
        if p > 2**n:
            break
        f, mult = local(p)
        h = p**f
        if h > 2**n:
            continue
        t = arb(p).log()
        k, q = f, h
        while q <= 2**n:
            counts[0 if p == 23 else f] += 1
            tau = k*t
            term = mult*t*(-(R+arb(1)/2)*tau).exp()
            for j in range(d+1):
                M[j] += term
                term = term*tau/(j+1)
            direct += mult*t*(-s*tau).exp()/(2*root)
            q *= h
            k += f
    via_moments = arb_series(M)(u)/(2*root)
    if min(g.prec, via_moments.prec, direct.prec) < d+1:
        raise ArithmeticError("insufficient Taylor order")
    for j in range(d+1):
        check_zero(via_moments[j]-direct[j], ("prime coefficient", n, j))
    return [g[j]-direct[j] for j in range(d+1)], counts


def run(stop=18):
    if not 13 <= stop <= 22:
        raise ValueError("use 13 through 22 for the in-memory sieve")
    ctx.prec = 448
    P = primes(2**stop)
    check_local(P)
    print("n | d | terms (23, split, swap, turn) | energy")
    for n in range(13, stop+1):
        a, counts = moments(n, P)
        value, _, _ = energy(a)
        if not 0 < value < 1:
            raise ArithmeticError((n, value))
        print(n, len(a)-1, counts, value.str(20))


if __name__ == "__main__":
    run()
