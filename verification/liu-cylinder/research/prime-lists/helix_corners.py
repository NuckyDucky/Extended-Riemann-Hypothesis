"""Exact lattice counts for the box of two choices in each of three prime directions."""
from functools import lru_cache
from itertools import product
from math import isqrt, prod


@lru_cache(None)
def counts(n):
    """Count every integer point, including both signs and a possible double root once."""
    if n < 0:
        return 0, 0

    def count(a):
        limit = isqrt(4*a*n//23)
        total = 0
        for y in range(-limit, limit + 1):
            disc = 4*a*n - 23*y*y
            u = isqrt(disc)
            if u*u == disc:
                total += sum((v-y) % (2*a) == 0 for v in {u, -u})
        return total
    return count(1), count(2)


def turns(ps, e):
    return prod(q**v for q, v in zip(ps, e, strict=True))


def check(ps, seeds):
    corners = list(product(range(2), repeat=len(ps)))
    rows = []
    patterns = set()
    # All phases at all vertices, from direct discriminant counts.
    for m in seeds:
        for e in product(range(3), repeat=len(ps)):
            n = m*turns(ps, e)
            signed = []
            for b in corners:
                a, c = counts(n*turns(ps, b))
                u = [i+j for i, j in zip(e, b)]
                assert a+2*c == 4*prod(i+1 for i in u)
                assert a-c == (-2 if m == 13 else 4)*prod((1,-1,0)[i % 3] for i in u)
                signed.append((a > c) - (a < c))
            assert any(signed)
            assert sum(bool(k) for k in signed) == 2**e.count(0)
            patterns.add(tuple(signed))
    assert len(patterns) == 2*3**len(ps)
    # Each choice of the sole distinguishing corner changes the two starts.
    for s in corners:
        common = prod(ps)*turns(ps, s)
        starts = tuple(common*m for m in seeds)
        for b in corners:
            t = turns(ps, b)
            x, y = (counts(t*n) for n in starts)
            assert (x != y) == (s == b)
            if s == b:
                rows.append((t, starts, x, y))
    return patterns, sorted(rows)



def adaptive(ps, n):
    # Heights only. At most one signed measurement follows.
    def height(n):
        x, y = counts(n)
        return x + 2*y
    h = height(n)
    if h == 0:
        return (0,)*len(ps), (lambda k: (0, 0))
    rises = [height(n*p)-h for p in ps]
    if not any(rises):
        # Empty tuple of axes, or n = 0. In the latter case both counts are one.
        x, y = counts(n)
        return (0,)*len(ps), (lambda k: (x, y))
    assert all(d > 0 and h % d == 0 for d in rises)
    e = tuple(h//d-1 for d in rises)
    pick = tuple(int(k % 3 == 2) for k in e)
    x, y = counts(n*turns(ps, pick))
    base_mass = h // prod(v+1 for v in e)
    base_diff = (x-y)*(-1)**sum(v % 3 == 1 for v in e)

    def recover(b):
        z = [i+j for i,j in zip(e,b,strict=True)]
        mass = base_mass*prod(v+1 for v in z)
        diff = base_diff*prod((1,-1,0)[v % 3] for v in z)
        assert (mass-diff) % 3 == 0
        return (mass+2*diff)//3, (mass-diff)//3
    return pick, recover


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use ordinary Python with assertions enabled.")
    for ps in ((), (2,), (2, 3), (2, 3, 29)):
        patterns, rows = check(ps, (13, 59))
        print(ps, len(patterns), "different nonzero signed pictures")
    for row in rows:
        print(*row)
    for ps in ((), (2,), (2, 3), (2, 3, 29)):
        for n in (-1, 0, 1):
            pick, recover = adaptive(ps, n)
            for k in product(range(3), repeat=len(ps)):
                assert recover(k) == counts(n*turns(ps, k))
    predictions = 0
    for ps in ((2, 3), (2, 3, 29), (2, 3, 13)):
        for n in range(1, 513):
            pick, recover = adaptive(ps, n)
            for k in product(range(3), repeat=len(ps)):
                assert recover(k) == counts(n*turns(ps, k))
                predictions += 1
    print(predictions, "predictions at positive starting levels")
    print(counts.cache_info().currsize, "distinct levels counted directly")
