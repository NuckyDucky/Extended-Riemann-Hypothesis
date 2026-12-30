"""Recompute the five first-return examples. Python 3.10+, standard library only.

Run python Seams.py to print a summary and verify the adjacent Seams.json.
Run python Seams.py --write to regenerate it. No input tables are used.

Intervals [lo, hi] enclose the true values, including endpoints. Computation
uses integers in units 10^-32. Decimal.ln is correctly rounded to 44 significant
digits. Since 1 < ln(p) < 100, its absolute error is below 10^-42. We widen
the scaled floor by one unit on each side. All other bounds use integer
square roots or outward integer divisions. The terminal energy continues to
infinity, while the matching integral stops at U even for isolated pieces.
"""
import argparse
import json
from bisect import bisect_left
from decimal import Decimal, localcontext, ROUND_HALF_EVEN
from functools import lru_cache
from math import isqrt
from pathlib import Path

X, U = 100, 10**6
CASES = [(481207, 6), (995573, 48), (972533, 768), (633497, 5280), (168269, 12471)]
S = 10**32
OUTPUT = Path(__file__).with_suffix(".json")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sign(p):
    """1 minus the number of roots, via deg gcd(x^p-x, x^3-x-1) over F_p."""
    def mul(a, b):
        x, y, z = a
        u, v, w = b
        c3, c4 = y*w + z*v, z*w
        return ((x*u+c3) % p, (x*v+y*u+c3+c4) % p, (x*w+y*v+z*u+c4) % p)

    def trim(poly):
        while poly and not poly[-1]:
            poly.pop()
        return poly

    a, b, e = (1, 0, 0), (0, 1, 0), p
    while e:
        if e & 1:
            a = mul(a, b)
        b = mul(b, b)
        e >>= 1
    f = [p-1, p-1, 0, 1]
    g = trim([a[0], (a[1]-1) % p, a[2]])
    while g:
        inv = pow(g[-1], -1, p)
        while len(f) >= len(g):
            offset, q = len(f)-len(g), f[-1]*inv % p
            for i, c in enumerate(g):
                f[offset+i] = (f[offset+i]-q*c) % p
            trim(f)
        f, g = g, f
    return 2-len(f)


def active_sites():
    sieve = bytearray([1])*(U+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(U)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((U-p*p)//p+1)
    sites, counts = [], {"C": 0, "T": 0, "S": 0}
    for p in range(X+1, U):
        if sieve[p] and p != 23:
            a = sign(p)
            counts[{1: "C", 0: "T", -2: "S"}[a]] += 1
            if a:
                sites.append((p, a))
    return sites, counts


def ceil_div(x, y):
    return -((-x)//y)


@lru_cache(None)
def inverse_root(x):
    return isqrt(4*S*S//x)  # floor(2S/sqrt(x))


@lru_cache(None)
def weight(p):
    r = isqrt(p*S*S)
    with localcontext() as ctx:
        ctx.prec = 44
        ctx.rounding = ROUND_HALF_EVEN
        a, b = Decimal(p).ln().as_integer_ratio()
    l = S*a//b
    return r*(l-1)//S, ceil_div((r+1)*(l+2), S)


def prices(sites):
    """V is the signed count. [lo/S,hi/S] tracks the weighted prefix."""
    v = peak = lo = hi = wl = wh = el = eh = 0
    first = None
    for i, (p, a) in enumerate(sites, 1):
        v += a
        peak = max(peak, abs(v))
        if v == 0 and first is None:
            first = i
        l, h = weight(p)
        lo += a*(l if a > 0 else h)
        hi += a*(h if a > 0 else l)
        q = sites[i][0] if i < len(sites) else U
        gap = inverse_root(p)-inverse_root(q)
        wl += abs(v)*max(0, gap-1)
        wh += abs(v)*(gap+1)
        # 2 integral from p to q of x^-3 dx, with q=infinity on the last step.
        num, den = (q*q-p*p, p*p*q*q) if i < len(sites) else (1, p*p)
        low_sq = 0 if lo <= 0 <= hi else min(lo*lo, hi*hi)
        el += low_sq*num//(S*den)
        eh += ceil_div(max(lo*lo, hi*hi)*num, S*den)
    return {"W": (wl, wh), "E": (el, eh), "weighted_residual": (lo, hi),
            "balance": v, "first_return": first, "peak_abs": peak}


def decimal_string(n):
    a, b = divmod(abs(n), S)
    return ("-" if n < 0 else "") + f"{a}.{b:032d}"


def interval(pair):
    check(pair[0] <= pair[1], "reversed interval")
    return [decimal_string(x) for x in pair]


def window(sites, start, n):
    k = bisect_left(sites, (start,))
    data = sites[k:k+n]
    check(len(data) == n and data[0][0] == start, "bad active window")
    # More than half of the x^-3/2 measure occurs before any jump.
    check(2*(inverse_root(X)-inverse_root(start)-1) >
          inverse_root(X)-inverse_root(U)+1, "zero median not certified")
    joint = prices(data)
    check(joint["first_return"] == n and joint["balance"] == 0, "not a first return")
    check(joint["weighted_residual"][0]*joint["weighted_residual"][1] > 0,
          "residual interval contains zero")
    cuts = [0] + [j for j in range(1, n) if j % 3] + [n]
    pieces = [prices(data[a:b]) for a, b in zip(cuts, cuts[1:])]
    check(len(pieces) == 2*n//3+1 and all(x["balance"] for x in pieces),
          "bad split")
    row = dict(start=start, end=data[-1][0], active=n, C=sum(a == 1 for _, a in data),
               S=sum(a == -2 for _, a in data), pieces=len(pieces),
               first_return=joint["first_return"], peak_abs=joint["peak_abs"],
               balance=joint["balance"], weighted_residual=interval(joint["weighted_residual"]))
    for key in ("W", "E"):
        jl, jh = joint[key]
        il, ih = (sum(piece[key][i] for piece in pieces) for i in (0, 1))
        check(0 < jl <= jh < il <= ih, "strict saving not certified")
        savings = S-ceil_div(S*jh, il), S-S*jl//ih
        row[key] = dict(joint=interval((jl, jh)), isolated_sum=interval((il, ih)),
                        saving_fraction=interval(savings),
                        saving_percent=interval([100*x for x in savings]))
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    sites, counts = active_sites()
    rows = [window(sites, start, n) for start, n in CASES]
    report = dict(X=X, U=U, prime_counts=counts, active_count=len(sites),
                  sign="1 - deg gcd(x^p-x,x^3-x-1) over F_p; C=1, T=0, S=-2",
                  cuts="0, interior active ranks not divisible by 3, n",
                  W="integral from X to U of abs(signed count) x^(-3/2) dx; median 0",
                  E="2 integral from 0 to infinity of abs(sum_{p<=x} sign(p) sqrt(p) ln(p))^2 x^(-3) dx",
                  savings="1 - joint / isolated_sum",
                  intervals="inclusive decimal endpoints, outward rounded", windows=rows)
    for row in rows:
        print(*(row[k] for k in ("start", "end", "active", "pieces", "peak_abs")),
              row["weighted_residual"][0], row["W"]["saving_percent"][0],
              row["E"]["saving_percent"][0])
    if args.write:
        OUTPUT.write_bytes((json.dumps(report, indent=2)+"\n").encode("utf-8"))
    check(json.loads(OUTPUT.read_text(encoding="utf-8")) == report, "receipt differs")
    print("Verified", OUTPUT.name)


if __name__ == "__main__":
    main()
