"""Finite tests only. Run with Python 3.9+ and redirect stdout to DegreeChecks.md."""
from fractions import Fraction as Q
from itertools import combinations, product
from time import perf_counter


def rank(rows, n, p):
    a = [list(row) for row in rows]
    k = 0
    for j in range(n):
        t = next((i for i in range(k, len(a)) if a[i][j] % p), None)
        if t is None:
            continue
        a[k], a[t] = a[t], a[k]
        inv = pow(a[k][j], -1, p)
        a[k] = [v * inv % p for v in a[k]]
        for i in range(k+1, len(a)):
            a[i] = [(v - a[i][j]*w) % p for v, w in zip(a[i], a[k])]
        k += 1
    return k


def det(a):
    if not a:
        return 1
    return sum((-1)**j * v * det([row[:j]+row[j+1:] for row in a[1:]])
               for j, v in enumerate(a[0]) if v)


def minor_rank(a, n, p):
    for k in range(min(n, len(a)), 0, -1):
        for rows in combinations(a, k):
            for cols in combinations(range(n), k):
                if det([[row[j] for j in cols] for row in rows]) % p:
                    return k
    return 0


def check(a, n, p):
    d = rank(a, n, p)
    assert d == minor_rank(a, n, p)
    S = [{j for j, v in enumerate(row) if v} for row in a]
    T = [[i for i, s in enumerate(S) if j in s] for j in range(n)]
    r = list(map(len, S))
    total = sum((Q(1, r[i]*len(T[j])) for i, s in enumerate(S) for j in s), Q())
    assert total <= d
    losses = []
    for sign in (1, -1):
        count = [0]*len(a)
        col = Q()
        for j, rows in enumerate(T):
            if not rows:
                continue
            w = min(rows, key=lambda i: (r[i], sign*i))
            count[w] += 1
            parts = [Q(r[i]-r[w], r[i]*r[w]*len(rows)) for i in rows]
            assert min(parts) >= 0
            assert sum(parts) == Q(1,r[w])-sum(Q(1,r[i]*len(rows)) for i in rows)
            col += sum(parts)
        W = [i for i, v in enumerate(count) if v]
        assert rank([a[i] for i in W], n, p) == len(W) <= d
        assert all(count[i] <= r[i] for i in W)
        row = sum(Q(r[i]-count[i], r[i]) for i in W)
        assert d-total == d-len(W)+row+col
        losses.append((d-len(W), row, col))
    cross = all((a[i][l]*a[b][j]-a[b][l]*a[i][j]) % p == 0
                for i,b in combinations(range(len(a)),2) for j in S[i]&S[b]
                for l in range(n))
    # Independently normalize each nonzero row at its first nonzero entry.
    blocks = {}
    for i,s in enumerate(S):
        if s:
            scale = pow(a[i][min(s)], -1, p)
            blocks[tuple(v*scale % p for v in a[i])] = s
    disjoint = all(x.isdisjoint(y) for x,y in combinations(blocks.values(),2))
    assert (total == d) == cross == disjoint
    if cross:
        assert len(blocks) == d
    return [1, d==0, cross, *(x>0 for x in losses[0]), losses[0]!=losses[1]]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    print("# Finite checks of the reciprocal degree bound\n")
    print("Each row exhausts the indicated prime field and shape. Empty shapes cover "
          "0×0 and both orientations with side lengths 1 through 4. Positive losses are "
          "counted separately and can overlap. Tie changes count changes in the loss triple "
          "when reversing the row tie order. Times are local wall seconds.\n")
    print("| p | rows × cols | cases | zero | tight | rank loss | row loss | column loss | tie changes | s |")
    print("|---:|:---|---:|---:|---:|---:|---:|---:|---:|---:|")
    grand = [0]*7
    start = perf_counter()
    for p in (2,3,5):
        groups = [[(0,0)]+[(m,n) for k in range(1,5) for m,n in [(k,0),(0,k)]]]
        groups += [[(m,n)] for m,n in product(range(1,5), repeat=2)
                   if m*n <= (6 if p==5 else 9)]
        for shapes in groups:
            tick = perf_counter()
            totals = [0]*7
            for m,n in shapes:
                for x in product(range(p),repeat=m*n):
                    a = [x[i*n:(i+1)*n] for i in range(m)]
                    try:
                        vals = check(a,n,p)
                    except AssertionError:
                        print("failure",p,m,n,a)
                        raise
                    totals = [v+w for v,w in zip(totals,vals)]
            grand = [v+w for v,w in zip(grand,totals)]
            shape = f"{m}×{n}" if len(shapes)==1 else "empty"
            print("",p,shape,*totals,f"{perf_counter()-tick:.4f}","",sep="|")
    print("|All|all",*grand,f"{perf_counter()-start:.4f}","",sep="|")
    a = [(1,1,0),(0,1,1),(1,0,1)]
    ranks = [rank(a,3,p) for p in (2,3,5)]
    assert ranks == [2,3,3]
    print("\nFor rows 110, 011, 101 the determinant is 2 and ranks over F₂, F₃, F₅ "
          "are 2, 3, 3. Modular elimination agrees with maximal nonzero minors on every case. "
          "Equality agrees with both overlapping-row cross multiplication and disjoint "
          "supports of distinct normalized nonzero rows. These finite checks do not certify Lean proofs.")
