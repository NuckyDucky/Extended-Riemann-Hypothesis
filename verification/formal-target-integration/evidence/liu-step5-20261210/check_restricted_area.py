"""Enclose the restricted tower's positive half-weight cell area at fixed eta=delta=1/4."""
import json
from bisect import bisect_right
from math import isqrt
from pathlib import Path

from check_rational_riesz import SCALE, log_bounds

SAMPLES = (4, 5, 6, 7, 8, 10, 12, 16)
HERE = Path(__file__).parent


def multiply_mod_cubic(a, b, p):
    """Multiply in F_p[x]/(x^3-x-1), with triples in increasing degree order."""
    c0 = a[0]*b[0]
    c1 = a[0]*b[1] + a[1]*b[0]
    c2 = a[0]*b[2] + a[1]*b[1] + a[2]*b[0]
    c3 = a[1]*b[2] + a[2]*b[1]
    c4 = a[2]*b[2]
    return ((c0+c3) % p, (c1+c3+c4) % p, (c2+c4) % p)


def root_count(p):
    # For p away from 23, nonsquare discriminant forces exactly one root.
    if pow(-23, (p-1)//2, p) != 1:
        return 1
    # A separable cubic of square discriminant splits or is irreducible.
    # Splitting is equivalent to x^p = x in its quotient algebra.
    result = (1, 0, 0)
    power = (0, 1, 0)
    exponent = p
    while exponent:
        if exponent & 1:
            result = multiply_mod_cubic(result, power, p)
        power = multiply_mod_cubic(power, power, p)
        exponent //= 2
    return 3 if result == (0, 1, 0) else 0


def prime_events(limit):
    is_prime = bytearray([1]) * limit
    is_prime[:2] = bytes(2)
    for p in range(2, isqrt(limit-1)+1):
        if is_prime[p]:
            is_prime[p*p::p] = bytes((limit-1-p*p)//p+1)
    events = {}
    support = {}
    for p in range(13, limit, 12):
        if not is_prime[p]:
            continue
        roots = root_count(p)
        if p <= 877:
            assert roots == sum((x**3-x-1) % p == 0 for x in range(p))
        coefficient = 8*(1-roots)
        if not coefficient:
            continue
        lo, hi = log_bounds(p)
        lo, hi = sorted((coefficient*lo, coefficient*hi))
        support[p] = (lo, hi)
        events[p] = (lo, hi)
        # Remove that same prime's two stored endpoints at m=2p.
        events[2*p] = (-lo, -hi)
    return support, events


def reciprocal_sqrt_bounds(m):
    lower = isqrt(SCALE*SCALE//m)
    upper = lower + (lower*lower*m != SCALE*SCALE)
    return lower, upper


def area_piece(left, right, score_lo, score_hi):
    lo_l, hi_l = reciprocal_sqrt_bounds(left)
    lo_r, hi_r = reciprocal_sqrt_bounds(right)
    weight_lo = 2*max(0, lo_l-hi_r)
    weight_hi = 2*(hi_l-lo_r)
    return (max(0, score_lo)*weight_lo//SCALE,
            (max(0, score_hi)*weight_hi+SCALE-1)//SCALE)


def check(t, support, events, boundaries):
    # exp U=t^4 and exp((1+delta)U)=t^5; the allowed exp(eta*U) is exactly t.
    left, right = t**4, t**5
    active = [(lo, hi) for p, (lo, hi) in support.items() if p <= left < 2*p]
    score_lo = sum(lo for lo, _ in active)
    score_hi = sum(hi for _, hi in active)
    area_lo = area_hi = positive_cells = negative_cells = 0
    start = left
    stops = boundaries[bisect_right(boundaries, left):bisect_right(boundaries, right-1)]
    for end in [*stops, right]:
        assert score_lo <= score_hi
        lo, hi = area_piece(start, end, score_lo, score_hi)
        area_lo += lo
        area_hi += hi
        if score_lo > 0:
            positive_cells += end-start
        if score_hi < 0:
            negative_cells += end-start
        if end < right:
            change_lo, change_hi = events[end]
            score_lo += change_lo
            score_hi += change_hi
        start = end
    if t == SAMPLES[0]:
        # Independently check all individual cells against direct prime membership.
        direct_lo = direct_hi = 0
        small_primes = [(p,w) for p,w in support.items() if left < 2*p and p < right]
        for m in range(left, right):
            cell = [w for p,w in small_primes if p <= m < 2*p]
            lo, hi = area_piece(m, m+1, sum(w[0] for w in cell), sum(w[1] for w in cell))
            direct_lo += lo
            direct_hi += hi
        assert max(direct_lo, area_lo) <= min(direct_hi, area_hi)
    assert area_lo <= area_hi
    verdict = "below" if area_hi <= t*SCALE else "above" if area_lo > t*SCALE else "unresolved"
    return {"t": t, "cellStart": left, "cellStopExclusive": right,
            "constantScoreIntervals": len(stops)+1, "strictlyPositiveCells": positive_cells,
            "strictlyNegativeCells": negative_cells, "positiveAreaScaled": [area_lo, area_hi],
            "allowance": t, "verdict": verdict}


def main():
    support, events = prime_events(SAMPLES[-1]**5)
    boundaries = sorted(events)
    rows = [check(t, support, events, boundaries) for t in SAMPLES]
    result = {"delta": "1/4", "eta": "1/4", "startLog": "4 log t",
              "score": "8 times the signed sextic prime log weight on 1 modulo 12",
              "fixedPointScale": SCALE, "windows": rows}
    HERE.joinpath("restricted-positive-areas.json").write_text(
        json.dumps(result, indent=2)+"\n", encoding="utf-8", newline="\n")
    for row in rows:
        print(row["t"], row["positiveAreaScaled"], row["allowance"], row["verdict"])


if __name__ == "__main__":
    main()
