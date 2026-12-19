"""Exact tests for the height 108 cube. Run with Python 3.10+ and assertions on."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod

from helix_corners import counts, turns
from helix_readings import channels, pair

AXES = (2, 3, 29)
FIRST = (393588, 1786284)


def divisors(n):
    return [i for i in range(1, n+1) if n % i == 0]


def shapes(n, d):
    if not d:
        yield (n,)
        return
    for x in divisors(n):
        for tail in shapes(n//x, d-1):
            yield x, *tail


def chi(x):
    return (0, 1, -1)[x % 3]


def colors(u):
    return sorted({2*b*chi(u//b) for b in divisors(u)})


def patterns(n, d):
    """n is half the height. The residual color belongs to the stripped start."""
    for row in shapes(n, d):
        for c in colors(row[-1]):
            yield row, c


def reading(state, k):
    row, c = state
    x = [a+b for a, b in zip(row[:-1], k, strict=True)]
    return pair(2*row[-1]*prod(x), c*prod(map(chi, x)))


def offsets():
    # The first omitted prime powers 256, 243 and 841 all exceed 174.
    return dict(sorted((turns(AXES, k), k) for k in product(range(8), range(5), range(2))
                       if turns(AXES, k) <= 174))


def direct():
    steps = offsets()
    for n, c in zip(FIRST, (-2, 4), strict=True):
        for m, k in steps.items():
            assert counts(m*n) == reading(((3, 3, 3, 2), c), k)
    assert [m for m in steps if counts(m*FIRST[0]) != counts(m*FIRST[1])] == [174]
    assert [counts(n*174) for n in FIRST] == [(84, 86), (88, 84)]
    # Compare with lattice enumeration even away from the two witnesses.
    checks = 0
    for n in range(1, 801):
        m = n
        e = []
        for p in AXES:
            v = 0
            while m % p == 0:
                v += 1
                m //= p
            e.append(v+1)
        h, c = channels(counts(m))
        assert h % 2 == 0
        state = ((*e, h//2), c)
        if h:
            assert c in colors(h//2)
        for scale, k in steps.items():
            assert counts(n*scale) == reading(state, k)
            checks += 1
    print(checks, "direct comparisons plus 58 checks of the two witnesses")


def search():
    ss = list(patterns(54, 3))
    assert len(ss) == len(set(ss)) == 140
    assert len({s[0] for s in ss}) == 80
    assert Counter(c == 0 for _, c in ss) == {True: 40, False: 100}
    rows = {m: [reading(s, k) for s in ss] for m, k in offsets().items()}
    ids = range(len(ss))
    assert len(rows) == 29

    def partition(ms, group=ids):
        buckets = defaultdict(list)
        for i in group:
            buckets[tuple(rows[m][i] for m in ms)].append(i)
        return buckets.values()

    def solves(ms, group=ids):
        return len(partition(ms, group)) == len(group)

    triple = partition((6, 58, 87))
    assert len(triple) == 139
    assert [[ss[i] for i in b] for b in triple if len(b) > 1] == [
        [((3, 3, 3, 2), -2), ((3, 3, 3, 2), 4)]]
    assert solves((6, 58, 87, 174))
    assert not any(solves(ms) for ms in combinations(rows, 3))
    # Check every set of four, pruning by the two mandatory visits.
    for m in (87, 174):
        assert not solves([j for j in rows if j != m])
    other = [j for j in rows if j not in (87, 174)]
    winners = [sorted((i, j, 87, 174)) for i, j in combinations(other, 2)
               if solves((i, j, 87, 174))]
    assert sorted(winners) == [[6, 58, 87, 174], [48, 58, 87, 174], [58, 87, 162, 174]]
    # Even if the original pair is given, each first visit has a bucket
    # where no single second visit can finish the reconstruction.
    for m in rows:
        assert any(not any(solves((t,), b) for t in rows) for b in partition((1, m)))
    # With three visits the third can depend on the first two heights alone.
    heights = defaultdict(list)
    for i in ids:
        heights[tuple(channels(rows[m][i])[0] for m in (24, 58))].append(i)
    assert len(heights) == 80
    for group in heights.values():
        xs = ss[group[0]][0][:-1]
        k = tuple(int(x % 3 == 0) for x in xs)
        assert solves((turns(AXES, k),), group)
    print("140 grids, 40 always equal. Fixed sets through 174", sorted(winners))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    direct()
    search()
