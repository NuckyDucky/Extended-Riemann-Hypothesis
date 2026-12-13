"""Recover the real root from an exact moment and N nonreal levels.

Place beside half_example.py and trace_example.py. The Newton moment identity and |u_k| >= k
are mathematical inputs. No real-root approximation enters the calculation.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import isqrt

from trace_example import inverse_root_floor, moment
from half_example import PH, PL, Q, coordinates, require, root_box, up

R = 10**40  # round each signed pair independently before summing


def refined_box(k):
    # Bisect the checked bracket until a sign is ambiguous or one unit remains.
    _, _, l, h = root_box(k)
    while h-l > 1:
        t = (l+h)//2
        xl, xh, al, ah = coordinates(t, t)
        if xh+ah < k*PL:
            l = t
        elif xl+al > k*PH:
            h = t
        else:
            break
    xl, xh, _, _ = coordinates(l, h)
    return xl, xh, l, h


def pair(box, r):
    """Enclose R times 2 Re(u^(-r)) for the supplied root box."""
    xl, xh, tl, th = box
    x, t = (xl+xh)//2, (tl+th)//2
    a, b = 1, 0
    for _ in range(r):
        a, b = a*x+b*t, b*x-a*t
    scale = 2*R*Q**r
    num, den = scale*a, (x*x+t*t)**r
    # The segment from the midpoint to u has length <= delta/Q and
    # modulus >= rho/Q. Integrate the derivative -r*z^(-r-1) on it.
    delta = (xh-x)+(th-t)
    rho = isqrt(xl*xl+tl*tl)
    error = up(scale*r*delta, rho**(r+1))
    return num//den-error, up(num, den)+error


def enclose(m, n, refine=True):
    require(m >= 1 and n >= 2, "positive moment and at least two levels")
    p, r = moment(m), 2*m
    lo, hi = p.numerator*R//p.denominator, up(p.numerator*R, p.denominator)
    for k in range(1, n+1):
        box = refined_box(k) if refine else root_box(k)
        a, b = pair(box, r)
        lo -= b
        hi -= a
    # Both signs are possible in the omitted sum. Inversion reverses order.
    tail = up(2*R, (r-1)*n**(r-1))
    require(hi >= lo > tail, "positive lower bound on inverse power")
    lower = inverse_root_floor(F(hi+tail, R), r, R)
    upper = inverse_root_floor(F(lo-tail, R), r, R)+1
    return p, tail, (lo-tail, hi+tail), (lower, upper)


def decimal(v):
    return f"{v//R}.{v%R:040d}"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int, nargs="?", default=8)
    parser.add_argument("N", type=int, nargs="?", default=64)
    parser.add_argument("--coarse", action="store_true", help="skip extra bisection")
    args = parser.parse_args()
    if not (1 <= args.m <= 12 and 2 <= args.N <= 65536):
        parser.error("choose 1 <= m <= 12 and 2 <= N <= 65536")
    p, tail, _, (l, h) = enclose(args.m, args.N, not args.coarse)
    print(f"m = {args.m}    N = {args.N}    p_m = {p}")
    print(f"Absolute pair tail <= {decimal(tail)}")
    print(f"Dottie number in [{decimal(l)}, {decimal(h)}]")


if __name__ == "__main__":
    main()
