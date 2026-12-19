"""Finite regressions for the counting identities. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, prod

from helix_colors import divisors, patterns, reading


@lru_cache(None)
def tuples(n, factors):
    """Ordered factorizations of n into the given number of positive factors."""
    if factors == 1:
        return 1
    return sum(tuples(n//a, factors-1) for a in divisors(n))


def signed_population(d, n):
    # The last factor represents a residual color. All the multiples of
    # three in that factor must be identified, for each fixed height row.
    quiet = tuples(n//3, d+1) if n % 3 == 0 else 0
    live = tuples(n, d+2) - (tuples(n//3, d+2) if n % 3 == 0 else 0)
    return quiet, live


def check_counts():
    for d, n in product(range(5), range(1, 73)):
        ss = list(patterns(n, d))
        assert len(ss) == len(set(ss))
        quiet, live = signed_population(d, n)
        assert sum(c == 0 for _, c in ss) == quiet
        assert len(ss) == quiet + live
        if d:
            assert len(ss) == sum(sum(signed_population(d-1, t)) for t in divisors(n))
    print("360 complete enumerations at half-heights 1 through 72")


def check_visits():
    for d, k in product(range(5), range(6)):
        # Omission -1 keeps every prime.
        steps = [tuple(int(i != j) for i in range(d)) for j in range(-1, d)]
        ss = list(patterns(2*3**k, d))
        assert len({tuple(reading(s, q) for q in steps) for s in ss}) == len(ss)
        signs = Counter((c > 0) - (c < 0) for _, c in ss)
        b = comb(k+d, d)
        lag = comb(k+d-1, d) if k else 0
        assert signs == Counter({1: (d+1)*b, 0: (d+1)*lag, -1: b})
    print("Fixed visits and three signs in 30 dimension and height combinations")


def check_words():
    for d in range(1, 7):
        # Stars multiply the current slot by 3. Bars start the next slot.
        words = [w for w in product((1, 0), repeat=2*d) if sum(w) == d]
        pairs = [w for w in words if w[-1]]
        generated = []
        for w in pairs:
            for u in (w, tuple(1-i for i in w)):
                row = [1]
                for i in u:
                    if i:
                        row[-1] *= 3
                    else:
                        row.append(1)
                assert prod(row) == 3**d
                generated.append(((*row[:-1], 2*row[-1]), -2*row[-1]))
                for j in range(d+1):
                    q = list(row)
                    q[j] *= 2
                    generated.append((tuple(q), 2*q[-1]))
                    if u[-1]:
                        generated.append((tuple(q), 0))
        assert len(generated) == len(set(generated)) == (3*d+5)*len(pairs)
        assert set(generated) == set(patterns(2*3**d, d))
        c = comb(2*d, d)
        assert sum(s < 0 for _, s in generated) == c
        print(f"d={d}    grids={len(generated):5}    negative={c:4}    "
              f"pi reading={float(Fraction(16**d, d*c*c)):.9f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_counts()
    check_visits()
    check_words()
