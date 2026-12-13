"""Enclose the Dottie number using only the nonreal levels and a tail estimate.

Keep half_example.py and integer_example.py beside this file. The product
identity and the bound on log(P_N/d) are mathematical inputs. Python verifies
the root boxes, rounds the partial product outward and applies that bound.
"""
from argparse import ArgumentParser
from fractions import Fraction as F

from half_example import PH, PL, Q, exp_point, fixed, require, root_box, up
from integer_example import log_upper


def partial_product(n):
    """Enclose Q times the product of (pi*k)^2 / (x_k^2 + t_k^2)."""
    lo = hi = Q
    for k in range(1, n+1):
        xl, xh, tl, th = root_box(k)
        # The Q^2 factors in the numerator and denominator cancel.
        lo = lo*(PL*k)**2 // (xh*xh + th*th)
        hi = up(hi*(PH*k)**2, xl*xl + tl*tl)
    require(0 < lo <= hi, "positive partial product")
    return lo, hi


def enclose(n):
    """Return (product bounds, log-tail upper bound, d bounds), scaled by Q."""
    require(n >= 4, "at least four levels")
    lo, hi = partial_product(n)
    L = log_upper(21*n)
    bound = (L*L + 2*L + 2) / (F(PL, Q)**2 * n)
    tail = up(bound.numerator*Q, bound.denominator)
    # 0 <= log(P_N/d) <= tail/Q gives P_N / exp(tail/Q) <= d <= P_N.
    exp_hi = exp_point(tail)[1]
    return (lo, hi), tail, (lo*Q//exp_hi, hi)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("N", nargs="?", type=int, default=4096)
    n = parser.parse_args().N
    if not 4 <= n <= 1_000_000:
        parser.error("choose N between 4 and 1000000")
    (pl, ph), tail, (dl, dh) = enclose(n)
    print(f"N = {n}    P_N in [{fixed(pl)}, {fixed(ph, True)}]")
    print(f"0 <= log(P_N/d) <= {fixed(tail, True)}")
    print(f"Dottie number d in [{fixed(dl)}, {fixed(dh, True)}]")


if __name__ == "__main__":
    main()
