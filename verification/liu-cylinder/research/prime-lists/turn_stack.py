"""Exact coefficient checks for a full turn on Liu's interval lists.

The interval starts are log(a) with a rational. Raw heights are rational.
We use beta = log(11/10). The entry 0 denotes log(11/10) and a prime p
denotes log(p). No floating point evaluation of logarithms is needed.
"""
from bisect import bisect_left, bisect_right
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from random import Random

from check_lists import G, e, inv, mul, cls, primes
from helix_corners import counts

R = F(10, 11)
LIMIT = 18_000


def cubic_class(p):
    # Independently check the ellipse selector at every prime used.
    roots = sum((x*x*x - x - 1) % p == 0 for x in range(p))
    got = counts(p)
    assert got == {0: (0, 2), 1: (0, 0), 3: (4, 0)}[roots], (p, roots, got)
    return [g for g in G if cls(g) == roots]


def table():
    rows = []
    for p in primes(LIMIT):
        base = cubic_class(p)
        n, power = 1, [e] * len(base)
        while n*p <= LIMIT:
            n *= p
            power = [mul(g, h) for g, h in zip(base, power)]
            rows.append((n, p, tuple(power)))
    return sorted(rows)


ROWS = table()
LEVELS = [row[0] for row in ROWS]


def window(x):
    assert x/R <= LIMIT
    # Include both endpoints. Their weights vanish.
    return ROWS[bisect_left(LEVELS, R*x):bisect_right(LEVELS, x/R)]


def tidy(coeff):
    return {p: a for p, a in coeff.items() if a}


def integral(sites):
    """Integrate the raw heights against exp(-t), allowing signed copies."""
    out = defaultdict(F)
    out[0] = -(1-R)*sum(n/a for a, _, n in sites)*sum(n for _, _, n in sites)/6
    for (a, g, n), (b, h, m) in product(sites, repeat=2):
        for t, p, group in window(b/a):
            mass = F(sum(mul(s, g) == h for s in group), len(group))
            z = 1/max(a*t, b) - R/min(a*t, b)
            out[p] += n*m*mass*max(F(0), z)
    return tidy(out)


@lru_cache(None)
def tent(x, c):
    """Unnormalized pulse, from the three ellipse readings and power map."""
    out = defaultdict(F)
    for t, p, _ in window(x):
        a, b = counts(p)
        base = {(4, 0): 3, (0, 0): 1, (0, 2): 0}[a, b]
        j, z = 0, t
        while z > 1:
            assert z % p == 0
            z //= p
            j += 1
        order = {3: 1, 1: 2, 0: 3}[base]
        active = 3 if j % order == 0 else base
        if cls(c) == active:
            prob = F(1, {3: 1, 1: 3, 0: 2}[active])
            out[p] += prob*max(F(0), min(x/t-R, 1-R*x/t))
    return tidy(out)


def triangles(sites):
    """Sum signed chord differences before choosing a sign."""
    out = defaultdict(F)
    for (a, g, n), (b, h, m) in combinations(sorted(sites), 2):
        x, c = b/a, mul(h, inv(g))
        for z, v in ((x/8, -1), (x, F(9, 8)), (8*x, -F(1, 8))):
            for p, w in tent(z, c).items():
                out[p] += n*m*v*w/b
    return tidy(out)


def copy(sites, layer, sign=1):
    return [(a*8**layer, g, sign*n) for a, g, n in sites]


def check(sites, depth):
    stack = [z for a in range(depth) for z in copy(sites, a)]
    assert all(a > 0 and n >= 0 for a, _, n in stack)
    # Independent calculation with two signed endpoints.
    left = integral(sites + copy(sites, depth, -1))
    right = triangles(stack)
    assert 0 not in left and left == right, (left, right)
    return len(left)


def test():
    rng = Random(12237)
    tests = terms = 0
    for d in range(1, 4):
        for z in range(8):
            # Deliberate repeats after stacking. Same-label starts in the
            # original list are separated by more than beta.
            g, h, k = rng.sample(G, 3)
            data = [(F(1), g, F(1)), (F(1), h, F(2)), (F(21, 20), k, F(4, 5)),
                    (F(8), g, F(1, 8)), (F(29), rng.choice(G), F(z+1, 3))]
            if d < 3:
                data.extend([(F(31), g if data[-1][1] != g else h, F(5, 7)),
                             (F(59), g, F(3))])
            terms += check(data, d)
            tests += 1
    # Square of a turn, a swap and a completely split prime.
    for p in (29, 37, 59):
        # Pick the ratio so this square appears in the upper reading.
        for h in G:
            data = [(F(1), e, F(1)), (F(p*p, 8), h, F(1))]
            expected = ((p == 29 and cls(h) == 0) or (p in (37, 59) and h == e))
            assert (p in triangles(data)) == expected
            terms += check(data, 1)
            tests += 1
    print(tests, "exact comparisons with", terms, "nonzero prime coefficients")
    print(len(ROWS), "prime powers through", LIMIT, "above the prime cutoff 23")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use ordinary Python with assertions enabled.")
    test()
