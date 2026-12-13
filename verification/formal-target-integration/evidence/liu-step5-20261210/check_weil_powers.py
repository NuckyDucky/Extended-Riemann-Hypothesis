"""Measure unramified Frobenius powers on the four complete wheel windows."""
import argparse
import json
from math import gcd, isqrt, lcm
from pathlib import Path

from check_late_cylinder import FINE, SCALE, ceil_div, fine_log_bounds, fine_reciprocal_sqrt_bounds, log_bounds
from check_restricted_area import root_count

HERE = Path(__file__).resolve().parent
PARAMETERS = (32, 36, 40, 48)


def prime_powers(limit):
    rows = []
    for p in range(5, isqrt(limit) + 1):
        if p == 23 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        order = {3: 1, 1: 2, 0: 3}[root_count(p)]
        residue_order = 1 if p % 12 == 1 else 2
        base_degree = lcm(residue_order, 2 if order == 2 else 1)
        upper_degree = lcm(residue_order, order)
        power, k = p * p, 2
        log_lo, log_hi = log_bounds(p)
        while power <= limit:
            order_after = order // gcd(k, order)
            mark = {1: -16, 2: 0, 3: 8}[order_after] if pow(p, k, 12) == 1 else 0
            # Independent unramified Euler coefficients from residue degrees.
            assert mark == 8 * (k % base_degree == 0) - 24 * (k % upper_degree == 0)
            if mark:
                lo, hi = sorted((mark * log_lo, mark * log_hi))
                rows.append((power, k, lo, hi))
            power *= p
            k += 1
    return rows


def measure(rows, t, squares_only):
    left, right = t**4, t**5
    events = {}
    mass_lo = mass_hi = 0
    for n, k, lo, hi in rows:
        if squares_only and k != 2:
            continue
        if n <= left < 2*n:
            mass_lo += lo
            mass_hi += hi
        for x, sign in ((n, 1), (2*n, -1)):
            if left < x < right:
                dl, dh = events.get(x, (0, 0))
                # Remove the same endpoints that entered the running sum.
                events[x] = dl + sign*lo, dh + sign*hi

    signed_lo = signed_hi = negative_hi = 0
    last = left
    for x in sorted([*events, right]):
        l0, l1 = fine_reciprocal_sqrt_bounds(last)
        r0, r1 = fine_reciprocal_sqrt_bounds(x)
        widths = (2*max(0, l0-r1), 2*(l1-r0))
        assert mass_lo <= mass_hi
        products = [v*w for v in (mass_lo, mass_hi) for w in widths]
        signed_lo += min(products)
        signed_hi += max(products)
        negative_hi += max(0, -mass_lo)*widths[1]
        dl, dh = events.get(x, (0, 0))
        mass_lo += dl
        mass_hi += dh
        last = x

    # Mean height in log cutoff. The full interval has log width log(t).
    log_t = fine_log_bounds(t)
    ratios = [(s, d) for s in (signed_lo, signed_hi) for d in log_t]
    return {
        "logMeanScaled": [min(s//d for s, d in ratios), max(ceil_div(s,d) for s,d in ratios)],
        "negativeAreaUpperScaled": ceil_div(negative_hi, FINE),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rows = prime_powers(max(PARAMETERS)**5)
    result = {"scale": SCALE, "excludedRamifiedPrimes": [2,3,23],
              "windows": [{"t":t, "squares":measure(rows,t,True), "allHigherPowers":measure(rows,t,False)}
                          for t in PARAMETERS]}
    dest = HERE/"weil-powers.json"
    if args.write:
        dest.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8", newline="\n")
    else:
        assert json.loads(dest.read_text(encoding="utf-8")) == result
    print(json.dumps(result))


if __name__ == "__main__":
    main()
