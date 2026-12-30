"""Exact certificate for the two signed arithmetic displays on 81 addresses.

All output coordinates and input addresses start at 0. Address j+27*a
is component a of the triple with address j. Column order is 0,...,80.
Coefficients live in F_3. Operations are on the totals in Cylinders.formula,
not on the integers before normalization.

    python -B WidthSplice.py --write  # derive the signed witnesses and inverses
    python -B WidthSplice.py          # validate the stored data against the displays

Python standard library only. Verification uses both polynomial impulses and
the recursive display in WidthDictionary, with an independent bitwise rank check.
"""
import argparse
import json
from collections import Counter
from pathlib import Path

from WidthDictionary import columns, totals, TABLES, histogram, tag

N, H = 81, 27
OUT = Path(__file__).with_suffix(".json")
I = [tuple(int(i == j) for i in range(N)) for j in range(N)]


def impulse(k):
    # A digit a at level t chooses tap pair (e,o) from its last mask.
    # The twist interchanges 1 and 2 only after the all-zero lower digits.
    # Multiply x^k by 1-x^(-t*e)+x^(-t*o), modulo x^N-1, for t=1,3,9,27.
    v = Counter({k: 1})
    for t in (1, 3, 9, 27):
        a = (k//t) % 3
        r = (0, 2, 1)[a] if k % t == 0 else a
        w = Counter()
        for pos, weight in v.items():
            w[pos] += weight
            w[(pos-t*(4, 2, 2)[r]) % N] -= weight
            w[(pos-t*(5, 5, 1)[r]) % N] += weight
        v = w
    return tuple(v[i] % 3 for i in range(N))


def matrices():
    from_digits = list(zip(*(impulse(k) for k in range(N))))
    triples = columns()
    from_tree = list(zip(*(triples[k % H][k//H] for k in range(N))))
    assert from_digits == from_tree
    minus = [tuple((-v if j < H else v) % 3 for j, v in enumerate(row)) for row in from_tree]
    for i in range(N):
        assert totals(as_triples(I[i])) == (tuple(r[i] for r in from_tree), tuple(r[i] for r in minus))
    return from_tree, minus


def as_triples(x):
    return tuple(zip(x[:H], x[H:2*H], x[2*H:]))


def mul(a, x):
    return tuple(sum(v*w for v, w in zip(row, x, strict=True)) % 3 for row in a)


def times(a, b):
    return list(zip(*(mul(a, col) for col in zip(*b, strict=True))))


def reduce(rows):
    # The leading block is the input matrix. The trailing block is a record
    # of the row operations, yielding the inverse when the matrix is invertible.
    m, n = len(rows), len(rows[0])
    a = [list(r)+[int(i == j) for i in range(m)] for j, r in enumerate(rows)]
    pivots, det = [], 1
    for j in range(n):
        k = len(pivots)
        t = next((h for h in range(k, m) if a[h][j]), None)
        if t is None:
            continue
        pivots.append(j)
        if t != k:
            a[t], a[k] = a[k], a[t]
            det = -det
        det *= a[k][j]
        if a[k][j] == 2:
            a[k] = [(-v) % 3 for v in a[k]]
        for h in range(m):
            if h != k and a[h][j]:
                a[h] = [(x-a[h][j]*v) % 3 for x, v in zip(a[h], a[k])]
    if len(pivots) == m == n:
        assert all(r[:n] == [int(i == j) for i in range(n)] for j, r in enumerate(a))
        return n, det % 3, [tuple(r[n:]) for r in a]
    free = next(i for i in range(n) if i not in pivots)
    x = [int(i == free) for i in range(n)]
    for k, j in enumerate(pivots):
        x[j] = (-a[k][free]) % 3
    assert any(x) and not any(mul(rows, x))
    return len(pivots), 0, x


def rank(rows, indices=False):
    # Independent rank by two disjoint bit planes. Pivot on the least live bit.
    basis = {}
    chosen = []
    for i, row in enumerate(rows):
        a = sum(1 << j for j, v in enumerate(row) if v == 1)
        b = sum(1 << j for j, v in enumerate(row) if v == 2)
        while a | b:
            p = (a | b) & -(a | b)
            if p & b:
                a, b = b, a
            if p not in basis:
                basis[p] = (a, b)
                chosen.append(i)
                break
            # Subtract a normalized row. Each nonzero input is +1 or -1.
            c, d = basis[p]
            z, w = ~(a | b), ~(c | d)
            a, b = (z & d) | (w & a) | (b & c), (z & c) | (w & b) | (a & d)
            assert not (a & b) and not (p & (a | b))
    return chosen if indices else len(chosen)


def encode_sign(x):
    return "".join("+" if j == 1 else "-" for j in x)


def decode_sign(s):
    assert len(s) == N and set(s) <= set("+-")
    return tuple(1 if c == "+" else -1 for c in s)


def derive(u, v):
    table = []
    for k in range(N+1):
        r, det, data = reduce(u[:k]+v[k:])
        rec = {"cut": k, "rank": r, "det": det}
        if det:
            rec["inverse"] = ["".join(map(str, row)) for row in data]
        else:
            # Every F_3 vector is a difference of two full sign words.
            left = [-1 if i == 1 else 1 for i in data]
            right = [-1 if i == 2 else 1 for i in data]
            assert all((a-b) % 3 == x for a, b, x in zip(left, right, data))
            rec["collision"] = [encode_sign(left), encode_sign(right)]
        table.append(rec)
    OUT.write_text(json.dumps({"field": 3, "width": N, "cuts": table}, indent=1)+"\n", encoding="utf8")

def conditional(u):
    # Values of the first reading determine independent sets of ambiguous
    # triples. The possible second readings are translates of a signed subset
    # of these response columns. Pick coordinates before seeing any 139 values.
    dual_block = [r[:H] for r in u[2*H:]]
    assert rank(dual_block) == H
    # Check every one-column change and two-column combination directly.
    # Higher-cardinality subsets are full column rank by restriction.
    sets = [tuple(range(k)) for k in range(H+1)]
    sets += [(i,) for i in range(H)] + [(i,j) for i in range(H) for j in range(i+1,H)]
    for active in sets:
        rows = [tuple(r[j] for j in active) for r in dual_block]
        take = rank(rows, indices=True)
        assert len(take) == len(active) == rank([rows[j] for j in take])
        left, right = [], []
        for j, (table, _) in enumerate(TABLES):
            b = next(group for group in table if len(group) == 1 + (j in active))
            left.append(b[0][1])
            right.append(b[-1][1])
        assert all(tag(j==0,x) == tag(j==0,y) for j,(x,y) in enumerate(zip(left,right)))
        y1,z1 = totals(left)
        y2,z2 = totals(right)
        assert y1 == y2
        delta = [(left[j][0]-right[j][0]) % 3 for j in active]
        assert tuple((z1[i+2*H]-z2[i+2*H]) % 3 for i in take) == mul([rows[i] for i in take],delta)
    assert all(r[0] for r in u)
    print("last 27 rows, first-component minor",reduce(dual_block)[:2],
          "conditional sets tested",len(sets),"uniform mean",histogram()[1])


def verify(u, v):
    obj = json.loads(OUT.read_text(encoding="utf8"))
    assert (obj["field"], obj["width"], len(obj["cuts"])) == (3, N, N+1)
    full, failed, ranks = [], 0, []
    assert rank(u) == rank(v) == 54 and rank(u[:54]) == 54 and rank(v[54:]) == H
    print("polynomial impulses = recursive display for 81 addresses, both readings")
    for k, rec in enumerate(obj["cuts"]):
        a = u[:k]+v[k:]
        r = rank(a)
        assert rec["cut"] == k and rec["rank"] == r == rank(v[:k]+u[k:])
        ranks.append(r)
        if r == N:
            full.append(k)
            b = [tuple(map(int,s)) for s in rec["inverse"]]
            assert len(b) == N and all(len(t) == N and set(t) <= {0,1,2} for t in b)
            assert times(a,b) == times(b,a) == I
            assert rec["det"] == reduce(a)[1]
            print("cut",k,"determinant",rec["det"],"both products equal I")
        else:
            assert rec["det"] == 0
            x, y = map(decode_sign, rec["collision"])
            assert x != y and mul(a,x) == mul(a,y)
            u1,v1 = totals(as_triples(x))
            u2,v2 = totals(as_triples(y))
            assert u1[:k]+v1[k:] == u2[:k]+v2[k:] and (u1,v1) != (u2,v2)
            failed += 1
    assert full == [45,46,49,51,54] and failed == 77
    assert ranks[53:56] == [80,81,80]
    print("all prefix cuts verified, invertible",full,"direct sign collisions",failed)
    print("ranks for cuts 53,54,55",*ranks[53:56])
    good = []
    for start in range(N):
        a = [v[i] if (i-start) % N < H else u[i] for i in range(N)]
        if rank(a) == N:
            good.append(start)
    assert good == [43,45,46,47,49,50,53,54]
    print("cyclic starts of a single length-27 signed window",good)
    print("stack complete 277 + each third of 139",*(rank(u+v[i:i+H]) for i in range(0,N,H)))
    conditional(u)
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--write",action="store_true",help="regenerate the local certificate before checking")
    m = matrices()
    if args.parse_args().write:
        derive(*m)
    verify(*m)
