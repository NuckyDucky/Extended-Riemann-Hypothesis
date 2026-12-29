"""Exact finite check of SliceComparison29.md, standard Python only."""
from fractions import Fraction as Q
from itertools import product

N = 4
D = range(N)
P = list(product(D, repeat=2))
Z = (0,) * N
J = (1,) * N


def e(*indices):
    return tuple(int(i in indices) for i in D)


def rank(rows):
    pivots = {}
    for row in rows:
        v = {i: Q(x) for i, x in enumerate(row) if x}
        while v:
            k = min(v)
            a = v[k]
            if k not in pivots:
                pivots[k] = {i: x/a for i, x in v.items()}
                break
            for i, x in pivots[k].items():
                t = v.get(i, 0) - a*x
                if t:
                    v[i] = t
                else:
                    v.pop(i, None)
    return len(pivots)


def face(x, y=Z):
    return tuple((a, b) for a, b in zip(x, y))


def block(f, g):
    return tuple(sum(f[a][i]*g[b][i] for i in range(2)) for a, b in P)


def reflected(term, letter):
    # After flip, v=0 leaves one contracted index in each block.
    f, g, h, k = term
    left = [tuple(k[letter][i]*f[a][j] for a in D) for i, j in product(range(2), repeat=2)]
    right = [tuple(g[b][j]*h[letter][i] for b in D) for i, j in product(range(2), repeat=2)]
    return left, right


def proj(u, d=0, x=e(0)):
    return tuple(u[N*a+d] for a in D) + tuple(sum(x[a]*u[N*a+b] for a in D) for b in D)


def run():
    interior = [(face(e(i)), face(e(j))) for i, j in P if i*j]
    axes = [(face(e(i), e(0)), face(e(0), e(1))) for i in D]
    axes += [(face(e(0)), face(e(0, 2))), (face(e(0, 1), e(0)), face(e(0), e(3)))]
    tops = interior + axes
    bottoms = [(face(J), face(J))] + [(face(e(i)), face(e(j))) for i, j in P[1:]]
    ordinary = [u+v for v in bottoms for u in tops]
    extra = [(face(e(0)), face(e(0)), face(e(i)), face(e(j))) for i, j in P if i*j]
    terms = ordinary + extra
    assert all(x in (0, 1) for t in terms for f in t for r in f for x in r)
    U = [block(*u) for u in tops]
    assert rank(U) == 15 and rank([block(*v) for v in bottoms]) == 16
    assert rank([proj(u) for u in U]) == 6
    assert rank([proj(block(*t[:2])) for t in terms]) == 7
    for t in extra:
        assert all(v == Z for side in reflected(t, 0) for v in side)
    assert (42+1+5)*(6+1) == 42*2*N
    A = [tuple(x*y for x in block(*t[:2]) for y in block(*t[2:])) for t in terms]
    assert rank(A) == len(A) == 249
    L = (1, -1, -1, -2, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0)
    assert sum(x != 0 for x in L) == 7
    target = tuple(int(a == c and b == d) for a, b in P for c, d in P)
    for j, (c, d) in enumerate(P):
        witness = tuple(x*int(i == j) for x in L for i in range(16))
        kills = all(sum(a*b for a, b in zip(row, witness)) == 0 for row in A)
        assert kills == (c*d == 0)
        assert sum(a*b for a, b in zip(target, witness)) == L[j]
    for axis in range(4):
        for fixed in product(D, repeat=3):
            idx = [sum(a*N**(3-i) for i, a in enumerate(fixed[:axis]+(x,)+fixed[axis:])) for x in D]
            assert rank([tuple(row[i] for i in idx) for row in A]) == 4
    # A shared term can only increase the whole-rank cost. Restrict to
    # the first 15 terms and enumerate all disjoint assignments there.
    right = []
    for t in ordinary[:15]:
        B = reflected(t, 0)[1]
        assert all(reflected(t, c)[1] == B for c in D)
        right.append({r for r in B if r != Z})
    ranks = {}
    costs = [10**6]*4
    for mask in range(1 << 15):
        R = frozenset(r for i, rows in enumerate(right) if mask >> i & 1 for r in rows)
        if R not in ranks:
            ranks[R] = rank(R)
        n = ranks[R]
        s = 15-mask.bit_count()
        assert s >= 15-4*n
        for m in range(1, 5):
            price = s+n*m*(m+1)+m*m
            costs[m-1] = min(costs[m-1], price)
            assert price >= 2*N*m or (n+1)*m >= N
    print("249 independent columns, projected ranks 6/7, 256 full slices, 7 disjoint nulls")
    print("32768 cover restrictions, minimum second costs", costs)


if __name__ == "__main__":
    run()
