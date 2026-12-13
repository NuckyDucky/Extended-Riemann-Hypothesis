"""Enclose the Dottie number using only integer and rational arithmetic.

The mathematical input is |p_m - d^(-2m)| <= 4 (4/9)^m. No root data
or transcendental function evaluations are needed. Python 3.8 or newer.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb, factorial


def moments(m):
    """Return [0, p_1, ..., p_m] from -v D'(v) = D(v) sum p_j v^j."""
    if m < 1:
        raise ValueError("positive moment required")
    # D(v) has constant term 1. Scale its coefficient a_j and the moment
    # p_j by (2j)! so the convolution involves only integers.
    a, p = [1], [0]
    for j in range(1, m+1):
        a.append((-4)**j//2 - (2 if j == 1 else 0))
        p.append(-j*a[j] - sum(comb(2*j, 2*i)*a[i]*p[j-i] for i in range(1, j)))
    return [F(value, factorial(2*j)) for j, value in enumerate(p)]


def moment(m):
    return moments(m)[m]


def inverse_root_floor(v, r, scale):
    """For positive rational v, return floor(scale * v^(-1/r)) exactly."""
    if v <= 0 or r < 1 or scale < 1:
        raise ValueError("positive value, power and scale required")
    target = scale**r * v.denominator // v.numerator
    l, h = 0, 1 << ((target.bit_length()+r-1)//r)
    while h-l > 1:
        j = (l+h)//2
        if j**r <= target:
            l = j
        else:
            h = j
    return l


def error(m):
    return 4*F(4, 9)**m


def enclose(m, places):
    """Outward decimal endpoints as integers in units of 10^(-places)."""
    p, e = moment(m), error(m)
    scale = 10**places
    lo = inverse_root_floor(p+e, 2*m, scale)
    hi = inverse_root_floor(p-e, 2*m, scale)+1
    return lo, hi


def ratio_check(p, m):
    """Return p_m/p_(m+1) and an upper bound on its absolute error for d^2."""
    a, b = p[m], p[m+1]
    ea, eb = error(m), error(m+1)
    if not (a > ea and b > eb):
        raise ArithmeticError("positive lower bounds required")
    # The exact ratio of the two inverse powers is d^2.
    ratio = a/b
    return ratio, (a+ea)/(b-eb)-ratio  # upper deviation is the larger one


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", nargs="?", type=int, default=180)
    parser.add_argument("--places", type=int, default=120)
    parser.add_argument("--exact", action="store_true", help="also print the rational moment")
    args = parser.parse_args()
    m, places = args.m, args.places
    if not (1 <= m <= 256 and 1 <= places <= 200):
        parser.error("choose 1 <= m <= 256 and 1 <= places <= 200")
    scale = 10**places

    def decimal(n):
        return f"{n//scale}.{n%scale:0{places}d}"

    p = moments(m+1)
    if args.exact:
        print(f"p_{m} = {p[m]}")
    lo, hi = enclose(m, places)
    a, b = decimal(lo), decimal(hi)
    print(f"m = {m}    Dottie number d")
    print(f"lower  {a}")
    print(f"upper  {b}")
    shared = next(i for i, (x, y) in enumerate(zip(a, b)) if x != y)
    print(f"Shared decimal places = {max(0, shared-2)}")
    print("Convergence of p_j / p_(j+1) to d^2")
    for j in sorted({max(1, m//4), max(1, m//2), m}):
        ratio, err = ratio_check(p, j)
        # Include the error from displaying a truncated ratio.
        v = int(scale*ratio)
        bound = err + ratio - F(v, scale)
        units = -(-bound.numerator*scale//bound.denominator)
        print(f"j = {j}    {decimal(v)}    absolute error <= {decimal(units)}")


if __name__ == "__main__":
    main()
