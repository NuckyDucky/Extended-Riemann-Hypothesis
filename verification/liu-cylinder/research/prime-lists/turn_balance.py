"""Integer certification of all count-to-log sign changes on a finite range.

The number of flips uses only integers. Bisection illustrates the crossing
positions in floating point and has no role in the sign certification.
"""
from bisect import bisect_right
from itertools import accumulate
from math import fsum, log

import numpy as np

from ellipse_replay import check, frobenius, primes, shells

SCALE = 2**64
ORDER = 20


def partial(a, b):
    """A lower bound for SCALE * log((b+a)/(b-a)), from the atanh series."""
    if not 0 <= 3*a <= b or not b:
        raise ValueError("argument exceeds 1/3")
    return sum((2*SCALE*a**k)//(k*b**k) for k in range(1, 2*ORDER, 2))


def intervals(s):
    # At argument <= 1/3 the omitted scaled tail is at most
    # SCALE*2*(1/3)**(2*ORDER+1)/(2*ORDER+1)/(1-1/9), strictly below one.
    k = 2*ORDER+1
    check(9*SCALE < 4*k*3**k, "tail")
    two = partial(1, 3)
    for p in s:
        h = p.bit_length()-1
        q = 2**h
        lower = h*two + partial(p-q, p+q)
        # Each of ORDER floors costs less than one unit per series.
        yield lower, lower + (h+1)*(ORDER+1)


def position(first, second):
    """Approximate one crossing. The examples bracket it between 0 and 2."""
    a, b = [log(p) for p in first], [log(p) for p in second]

    def gap(t):
        return 8*fsum(u**t for u in a) - fsum(v**t for v in b)

    lo, hi = 0., 2.
    check(gap(lo) > 0 > gap(hi), "example bracket")
    for _ in range(55):
        mid = (lo+hi)/2
        if gap(mid) > 0:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def main():
    top = 59*8**3
    p = primes(64*top)
    split = frobenius(p) == 1
    check(np.array_equal(shells(64*top, 1, 6)[p] == 4, split), "split tests")
    s = list(map(int, p[split]))
    lows, highs = zip(*intervals(s))
    lo = list(accumulate(lows, initial=0))
    hi = list(accumulate(highs, initial=0))

    def bounds(i, j):
        # Subtract like endpoints since each number is an exact sum of floors
        # or an exact sum of ceilings with the indicated extra allowance.
        return lo[j]-lo[i], hi[j]-hi[i]

    flips, empty, ties = 0, 0, []
    for n in range(1, top+1):
        i, j, k = (bisect_right(s, z*n) for z in [1, 8, 64])
        a, b = bounds(i, j)
        c, d = bounds(j, k)
        count = 8*(j-i)-(k-j)
        negative = 8*b < c
        positive = 8*a > d
        check(negative or positive, f"unresolved at {n}")
        check(not (count <= 0 and positive), "reverse crossing")
        flips += int(count > 0 and negative)
        empty += int(i == j or j == k)
        if not count:
            ties.append(n)
        if n in (59, 472, 3776, 30208):
            print(f"n={n:5d}   crossing near {position(s[i:j], s[j:k]):.10f}")
    check((flips, empty, ties) == (24786, 7, [25, 72, 73]), "totals")
    print(f"At {top} starts, {flips} strict reversals, {empty} with an empty side.")
    print(f"Count ties at {ties}. All log signs certified by integer bounds.")


if __name__ == "__main__":
    main()
