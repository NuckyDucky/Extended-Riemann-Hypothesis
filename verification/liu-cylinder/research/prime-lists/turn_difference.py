"""Replay split-prime turns at discriminant -23. Run with Python 3.10+ and NumPy."""
from fractions import Fraction as Q
from math import fsum, isclose, isqrt, log, prod, sqrt

import numpy as np

from ellipse_replay import check, frobenius, primes, shells


def coefficients(d):
    """Increasing powers in (z-1) times the first d linear factors."""
    c = [Q(-1), Q(1)]
    for j in range(1, d+1):
        c = [a - b / 8**j for a, b in zip(c + [Q(0)], [Q(0)] + c)]
    return c


def read(data):
    y = [b-a for a, b in zip(data, data[1:])]
    for j in range(1, len(data)-1):
        y = [a - b / 8**j for a, b in zip(y, y[1:])]
    return y[0]


def exact_checks():
    for d in range(17):
        c = coefficients(d)
        check(len(c) == d+2, "sample count")
        check(all(a*(-1)**k < 0 for k, a in enumerate(c)), "alternation")
        y = [Q((19*k+7)**3 % 31) for k in range(d+2)]
        g = read(y)
        check(g == sum(a*b for a, b in zip(c, y)), "recursive reading")
        for j in range(d+1):
            check(read([Q(8**(k*j)) for k in range(d+2)]) == 0, "polynomial")
        for r in [Q(1), Q(2), Q(8)]:
            cost = sum(abs(a)*r**k for k, a in enumerate(c))
            check(cost == (1+r)*prod(1+r/8**j for j in range(1, d+1)), "cost")
            check(cost <= 21, "envelope")
            q = [b + g*(-r)**k/cost for k, b in enumerate(y)]
            check(read(q) == 0, "fitted data")
            check(all(abs(a-b) == abs(g)*r**k/cost
                      for k, (a, b) in enumerate(zip(y, q))), "equal weighted error")
            # Recover the last fitted point by interpolating through all earlier ones.
            x = [8**k for k in range(d+2)]
            pred = sum(q[k]*prod(Q(x[-1]-x[j], x[k]-x[j])
                                 for j in range(d+1) if j != k) for k in range(d+1))
            check(pred == q[-1], "interpolating polynomial")
    print("Exact comparators and polynomial fits through order 16 agree.")


def prime_checks():
    start, depth = 59, 5
    limit = start * 8**depth
    p = primes(limit)
    split = frobenius(p) == 1
    check((shells(limit, 1, 6)[p] == 4) == split, "two split tests")
    s = p[split]
    print(f"Two split tests agree at all {len(p)} primes through {limit}.")
    turns = []
    for j in range(depth):
        n = start * 8**j
        turns.append([int(t) for t in s[(n < s) & (s <= 8*n)]])
    products = [prod(t) for t in turns]
    for j in range(depth-1):
        n = start * 8**j
        a, b = turns[j:j+2]
        left = products[j]**8
        right = products[j+1]
        g = fsum(map(log, a)) - fsum(map(log, b))/8
        check(isclose(8*g, log(left) - log(right), abs_tol=1e-9), "log product")
        check((g > 0)-(g < 0) == (left > right)-(left < right), "exact sign")
        margin = isqrt(n)*n.bit_length()**3
        check(left <= right << margin and right <= left << margin, "sample inequalities")
        print(f"n={n:5d}  counts={len(a):4d},{len(b):5d}  G1={g:+.7f}"
              f"  scaled={g/sqrt(n):+.7f}")
    x = np.arange(1, limit//64 + 1)
    theta = np.zeros(limit+1)
    theta[s] = np.log(s)
    np.cumsum(theta, out=theta)
    g = (theta[8*x]-theta[x]) - (theta[64*x]-theta[8*x])/8
    a = g/((1+sqrt(8))*(1+sqrt(8)/8))
    q0, q1, q2 = theta[x]+a, theta[8*x]-sqrt(8)*a, theta[64*x]+8*a
    check(np.abs((q2-q1) - 8*(q1-q0)) < 1e-8, "fitted straight line")
    print(f"Straight-line fits checked numerically at {len(x)} integer starts.")
    print(f"At {start} the maximum weighted error is {abs(a[start-1]):.7f}.")


if __name__ == "__main__":
    exact_checks()
    prime_checks()
