"""Centered integer cells in the splitting field of X^3-X-1.

Compare the residue polynomials in IntegerRotation.md against Taylor
coefficients before the change to real rotation coordinates.
"""
from math import comb
from flint import arb, arb_series, ctx
from finite_w import primes, local, check_local
from rotation_w import energy, check_zero


def integers(twice_Y):
    if not 2**14 <= twice_Y <= 2**22:
        raise ValueError("require 8192 <= Y <= 2097152")
    stop = twice_Y//2
    T = (arb(twice_Y)/2).log()
    R = (T/4).sqrt()
    d = int((T*T/16).floor().unique_fmpz())
    ctx.cap = d+3
    P = primes(stop)
    check_local(P)
    split = {p for p in P if p != 23 and local(p)[0] == 1}
    M = [arb(0) for _ in range(d+1)]
    for m in range(1, stop+1):
        t = arb(m).log()
        c = 1-6*t if m in split else 1
        w = c*(-(R+arb(1)/2)*t).exp()
        for j in range(d+1):
            M[j] += w
            w = w*t/(j+1)
    H = [M[0]/(2*R)]
    for k in range(1, d+1):
        H.append(sum((-1)**(k-l)*comb(k-1,l-1)*(2*R)**l*M[l] for l in range(1,k+1))/(4*R))
    value = sum(comb(2*d,d+k)*H[abs(k)]**2 for k in range(-d,d+1))/4**d
    Z = arb_series([0,1])
    root = R*(1-Z).sqrt()
    u = arb_series([0]+[-root[k] for k in range(1,d+1)])
    series = arb_series(M)(u)/(2*root)
    if series.prec < d+1:
        raise ArithmeticError("insufficient Taylor order")
    compare, B, Q = energy([series[j] for j in range(d+1)])
    for k in range(d+1):
        check_zero(H[k]-Q[k], ("residue polynomial", twice_Y, k))
    check_zero(value-compare, ("energy", twice_Y))
    if not 0 < value < 1:
        raise ArithmeticError((twice_Y, value))
    return value, len(split), H, B


def run(stop=18):
    ctx.prec = 448
    print("Y | d | split primes | integer energy")
    for m in [2**14, 24579]+[2**(k+1) for k in range(14, stop+1)]:
        val, count, H, _ = integers(m)
        print(m/2, len(H)-1, count, val.str(20), flush=True)


if __name__ == "__main__":
    run()
