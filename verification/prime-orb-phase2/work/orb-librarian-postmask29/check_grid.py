"""Offline exact checker for the fixed Grid draft. Standard library only.

python -B check_grid.py
python -B check_grid.py --width 2 --cover 12312312312
Cover digits 1 ordinary, 2 reflected, 3 both. Order base, lexicographic
positive grid pairs, special. This is a permutation of Lean's Fintype.equivFin.
"""
import argparse
from functools import lru_cache
from itertools import product
from random import Random
from time import perf_counter
import tracemalloc


def check(ok, *where):
    if not ok:
        raise AssertionError(where)


def rank(rows):
    # Fraction-free elimination. Each operation multiplies by a nonzero
    # integer and subtracts a multiple of an earlier pivot row.
    pivots = {}
    for row in rows:
        v = row.copy()
        while v:
            k = min(v)
            if k not in pivots:
                pivots[k] = v
                break
            p = pivots[k]
            a, b = p[k], v[k]
            v = {j: t for j in v.keys() | p.keys()
                 if (t := a*v.get(j, 0) - b*p.get(j, 0))}
    return len(pivots)


def tables(n, key):
    # A face is indexed [letter][u-index][v-index].
    if key is None:
        return tuple([((value(a),),) for a in range(n)] for value in
                     (lambda a: int(a == 1), lambda a: int(a == 1),
                      lambda a: -1, lambda a: int(a == 0)))
    i, j = key
    return ([((int(a == 1),), (int(i != 0 and a == i),)) for a in range(n)],
            [((int(b == 0),), (int(j != 0 and b == j),)) for b in range(n)],
            [((1,), (0,))]*n, [((1,), (0,))]*n)


def flip(t):
    # CylinderShop.flip exchanges faces 2 and 4 and transposes each table.
    return tuple([tuple(zip(*matrix)) for matrix in t[s]] for s in (0, 3, 2, 1))


def block(t, start, a, b, i, j):
    # CylinderShop.top or bottom, second face transposed times first.
    first, second = t[start][a], t[start+1][b]
    return sum(second[k][i]*first[k][j] for k in range(len(first)))


def sparse(values):
    return {i: x for i, x in enumerate(values) if x}


def channels(n, key):
    letters = range(n)
    t = tables(n, key)
    u, v = len(t[0][0]), len(t[0][0][0])
    check(u*v <= n and v == 1 and all(abs(x) <= 1 for face in t for matrix in face
          for row in matrix for x in row), key)
    ft = flip(t)
    check(flip(ft) == t, key, 'flip twice')
    ordinary = sparse(block(t, 0, a, b, 0, 0) for a in letters for b in letters)
    want = {n+1: 1} if key is None else {n: 1}
    if key is not None and key != (0, 0):
        want[n*key[0]+key[1]] = 1
    check(ordinary == want, key, ordinary)
    # Flags.coeff at d=0, x=e0. Take column zero and the zeroth row.
    proj = sparse([ordinary.get(n*a, 0) for a in letters] +
                  [ordinary.get(b, 0) for b in letters])
    check(proj == ({} if key is None else {1: 1}), key, proj)
    left, right = [], []
    for i, j in product(range(u), repeat=2):
        L = sparse(block(ft, 0, a, 0, i, j) for a in letters)
        # In this family face 3 is constant in c. Check this in the tables.
        check(all(row == ft[2][0] for row in ft[2]), key)
        R = sparse(block(ft, 2, 0, a, j, i) for a in letters)
        if key is None:
            expect_l, expect_r = {1: 1}, {1: -1}
        else:
            expect_l = {} if i else ({1: 1} if not j else ({key[0]: 1} if key[0] else {}))
            expect_r = {} if i else ({0: 1} if not j else ({key[1]: 1} if key[1] else {}))
        check(L == expect_l and R == expect_r, 'channel order', key, i, j, L, R)
        left.append(L)
        right.append(R)
    # Every term has a single ordinary channel. Bottom determines dependence
    # on the last two letters and separates the signed special term.
    check(block(t, 2, 0, 0, 0, 0) == (-1 if key is None else 1), key)
    check(block(t, 2, 0, 1, 0, 0) == (0 if key is None else 1), key)
    return ordinary, proj, left, right


def cases(r, w, samples, seed, custom):
    if custom:
        check(len(custom) == r and set(custom) <= set('123'), 'bad cover', r)
        yield tuple(map(int, custom))
    elif w == 2:
        yield from product((1, 2, 3), repeat=r)
    else:
        for s, t in product((1, 2, 3), repeat=2):
            yield (s,)*(r-1)+(t,)
        # Move a whole column, every column but one, or just one cell.
        for k in (1, (1 << w)-2, (1 << w)-1):
            for overlap in (2, 3):
                yield (1,)+tuple(overlap if j <= k else 1
                                  for i, j in product(range(1, 1 << w), repeat=2))+(2,)
        yield (1, 2)+(1,)*(r-3)+(2,)
        rng = Random(seed+w)
        for _ in range(samples):
            yield tuple(rng.randrange(1, 4) for _ in range(r))


def run(w, samples, seed, custom):
    start = perf_counter()
    n = 1 << w
    keys = [(0, 0), *product(range(1, n), repeat=2), None]
    r = len(keys)
    data = [channels(n, key) for key in keys]
    whole = rank(row[0] for row in data[:-1])
    projected = rank(row[1] for row in data[:-1])
    check(whole == (n-1)**2+1 and projected == 1, w)
    check(rank(data[-1][2]) == rank(data[-1][3]) == 1, w)
    check(all(L.get(0, 0) == 0 for L in data[-1][2]), 'frame', w)
    check((6 <= n and 8*(projected+3) <= 4*n) == (w >= 3), w)
    check(8*(whole+3) > 4*n, w)
    # Precompute only the small exhaustive case. Wider runs stream.
    if w == 2:
        @lru_cache(maxsize=2048)
        def ranks(mask):
            selected = [row for i, row in enumerate(data) if mask >> i & 1]
            return rank(row[0] for row in selected), rank(a for row in selected for a in row[3])
    minimum = 10**9
    count = 0
    for state in cases(r, w, samples, seed, custom):
        if w == 2:
            A = sum(1 << i for i, x in enumerate(state) if x & 1)
            B = sum(1 << i for i, x in enumerate(state) if x & 2)
            s, right = ranks(A)[0], ranks(B)[1]
        else:
            s = rank(row[0] for row, x in zip(data, state) if x & 1)
            right = rank(a for row, x in zip(data, state) if x & 2 for a in row[3])
        k = len({key[1] for key, x in zip(keys, state) if key and key[1] and x & 2})
        check(s >= (n-1)*(n-1-k) and (not k or right >= k+1), w, state)
        cost = s+2*right+1
        check(cost >= 2*n, w, state)
        minimum = min(minimum, cost)
        count += 1
    print(f'w={w} terms={r} whole={whole} projected={projected} room=32/{4*n} '
          f'covers={count} minCost={minimum} threshold={2*n} seconds={perf_counter()-start:.3f}')
    if w == 2:
        ranks.cache_clear()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--width', type=int, choices=range(2, 6))
    parser.add_argument('--samples', type=int, default=128)
    parser.add_argument('--seed', type=int, default=29)
    parser.add_argument('--cover')
    parser.add_argument('--memory', action='store_true')
    args = parser.parse_args()
    if args.cover and not args.width:
        parser.error('--cover requires --width')
    if args.samples < 0:
        parser.error('negative sample count')
    if args.memory:
        tracemalloc.start()
    start_time = perf_counter()
    for width in ([args.width] if args.width else range(2, 6)):
        run(width, args.samples, args.seed, args.cover)
    print(f'PASS elapsed={perf_counter()-start_time:.3f}s')
    if args.memory:
        print(f'peak traced Python memory={tracemalloc.get_traced_memory()[1]/1048576:.3f} MiB')
