"""Compute the integer-normalized band and corrected prefix (Python 3).

Place this file beside half_example.py. Input N uses the first 2N levels.
The bounds on 1/pi - q_N and A_N - J(1/2) are mathematical inputs.
Python encloses the finite sums and applies the bounds with outward rounding.
"""
from argparse import ArgumentParser
from fractions import Fraction as F

from half_example import PH, PL, Q, dottie, fixed, level, require, up


def twice_atanh(z):
    """Enclose log((1+z)/(1-z)) by 32 terms and a geometric remainder."""
    require(0 <= z <= F(1, 3), "log series range")
    lo = 2*sum(z**j / j for j in range(1, 65, 2))
    return lo, lo + 2*z**65 / (65*(1-z*z))


LOG2 = twice_atanh(F(1, 3))
PI_LO, PI_HI = F(PL, Q), F(PH, Q)


def log_upper(m):
    # m = 2^e * r with 1 <= r < 2, so (r-1)/(r+1) < 1/3.
    e = m.bit_length()-1
    p = 1 << e
    return e*LOG2[1] + twice_atanh(F(m-p, m+p))[1]


def block(start, stop):
    """Enclose the raw pair sum and sum of 2/k for start <= k < stop."""
    bl = bh = wl = wh = 0
    for k in range(start, stop):
        l, h = level(k)
        bl += l
        bh += h
        wl += 2*Q//k
        wh += up(2*Q, k)
    return (F(bl, Q), F(bh, Q)), (F(wl, Q), F(wh, Q))


def enclose(n):
    require(n >= 1, "positive band size")
    # Python level k represents rawPair (k-1). The prefix weight is 2 H_N.
    (sl, sh), (hl, hh) = block(1, n+1)
    (bl, bh), (wl, wh) = block(n+1, 2*n+1)
    dl, dh = dottie()
    ll, lh = LOG2
    al = F(Q, dh) + sl - (hh + 4*lh)/PI_LO
    ah = F(Q, dl) + sh - (hl + 4*ll)/PI_HI
    ql, qh = bl/wh, bh/wl
    old = bl/(2*lh), bh/(2*ll)

    # Apply the two one-sided estimates with upper bounds on their RHS.
    scale = PI_LO**3 * n**2
    q_error = 3*log_upper(42*n)**2 / (4*scale*wl)
    t = log_upper(21*n)
    a_error = (t*t + t + 4) / scale
    result = {
        "B_N": (bl, bh), "w_N": (wl, wh),
        "B_N / (2 log 2)": old, "q_N": (ql, qh), "A_N": (al, ah),
        "1/pi from q_N": (ql, qh + q_error),
        "J(1/2) from A_N": (al - a_error, ah),
    }

    # Diagnostic only. Direct pi bounds do not narrow either result above.
    rl, rh = 1/PI_HI, 1/PI_LO
    require(ql <= rh and rl <= qh + q_error, "residue check")
    if old[1] < rl and qh < rl:
        result["old error / new error"] = ((rl-old[1])/(rh-ql), (rh-old[0])/(rl-qh))
    return result


def display(bounds, places=12):
    a, b = bounds
    require(a <= b, "ordered interval")
    lo = a.numerator*Q//a.denominator
    hi = up(b.numerator*Q, b.denominator)
    return f"[{fixed(lo, False, places)}, {fixed(hi, True, places)}]"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("N", nargs="?", type=int, default=2048)
    n = parser.parse_args().N
    if not 1 <= n <= 500_000:
        parser.error("choose N between 1 and 500000")
    print(f"N = {n}    levels = {2*n}")
    results = enclose(n)
    for label, bounds in results.items():
        places = 3 if label == "old error / new error" else 12
        print(f"{label:>22} in {display(bounds, places)}")
    if "old error / new error" not in results:
        print("Error ratio unresolved at the current precision.")


if __name__ == "__main__":
    main()
