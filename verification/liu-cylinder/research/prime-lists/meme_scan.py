"""Replay the one-coordinate projection on the original norm scan.

Check both roundings in fixed-point integer arithmetic, not by comparing
two binary approximations to pi. Run from this directory with NumPy.
"""
from decimal import Decimal, localcontext
from math import isqrt
import numpy as np

from check_norms import LIMIT, odd_prime_bits


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def calibrate():
    # Decimal constants are exact. The two bounds on piHat and pi are from
    # SuperZeta.MemePrecision. Bound sqrt(23) by squaring the endpoints.
    with localcontext() as c:
        c.prec = 110
        low = Decimal("3.141592653589793238375823310552252")
        high = Decimal("3.14159265358979323846264338327950289")
        s = Decimal("4.79583152331271954")
        t = Decimal("4.79583152331271955")
        check(s*s < 23 < t*t, "square roots")
        lo = (2*low+3)*s*18963-844244
        hi = (2*high+3)*t*18963-844244
        check(Decimal("-0.0000056") < lo < hi < 0, "angular interval")
        check(-lo*13344 < Decimal("0.075"), "margin")
        print("scaled slope correction", lo, hi)
        print("worst-case displacement at b=13344 <=", -lo*13344)


def main():
    calibrate()
    check(LIMIT == 1024000000, "original prime range")
    prime, total = odd_prime_bits(LIMIT)
    check(total == 52005085, "rational prime count")
    seen = np.zeros_like(prime)
    count, max_b, max_label = 0, 0, 0
    # The two rational bounding readings use the lower correction
    # -56/10^7 and upper correction zero, respectively.
    scale = 10**7
    for b in range(1, isqrt((4*LIMIT)//23)+1):
        a = np.arange(1 if b % 2 else 2, isqrt(4*LIMIT-23*b*b)+1, 2, dtype=np.int64)
        p = (a*a+23*b*b)//4
        # The inclusive upper endpoint is even. Drop it before indexing
        # the packed odd sieve, just as in check_norms.mark_norms.
        odd = p % 2 == 1
        a, p = a[odd], p[odd]
        j = p//2
        mask = ((prime[j//8] >> (j % 8)) & 1) != 0
        a, p, j = a[mask], p[mask], j[mask]
        if not len(p):
            continue
        np.bitwise_or.at(seen, j//8, (1 << (j % 8)).astype(np.uint8))
        exact = 18963*a + 844244*b
        check(int(exact.max())*scale+scale//2 < 2**63, "signed word")
        lo = (18963*scale*a + (844244*scale-56)*b + scale//2)//scale
        hi = (18963*scale*a + 844244*scale*b + scale//2)//scale
        check(np.array_equal(lo, hi) and np.array_equal(lo, exact), ("round", b))
        y = (4589*lo) % 18963
        x = (lo-844244*y)//18963
        check(np.array_equal(a,x) and np.all(y == b), ("point", b))
        check(np.array_equal(x*x+23*y*y,4*p), ("norm", b))
        count += len(p)
        max_label = max(max_label, int(exact.max()))
        max_b = b
    distinct = sum(int(np.unpackbits(block).sum()) for block in np.array_split(seen, 64))
    check(count == distinct == 8667073, "distinct prime count")
    print("primes", total, "decoded", count, "distinct norms", distinct)
    print("largest b", max_b, "largest label", max_label)


if __name__ == "__main__":
    main()
