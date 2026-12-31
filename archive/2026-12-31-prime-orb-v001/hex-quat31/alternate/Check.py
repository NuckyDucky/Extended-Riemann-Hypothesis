"""Exact block-pencil tests using rational arithmetic only. No external input."""
from fractions import Fraction as F
from math import prod


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def scale(c, x):
    return tuple(c * y for y in x)


def left(q):
    a, b, c, d = q
    return [[a, -b, -c, -d], [b, a, -d, c], [c, d, a, -b], [d, -c, b, a]]


def mv(M, x):
    return tuple(sum(a*b for a, b in zip(row, x)) for row in M)


def mul(q, x):
    return mv(left(q), x)


def power(q, n):
    a = (1, 0, 0, 0)
    for _ in range(n):
        a = mul(a, q)
    return a


def stream(terms, n):
    return add(*(mul(power(q, n), c) for q, c in terms))


def hankel(terms, m, start):
    return [sum((left(stream(terms, start+i+j))[k] for j in range(m)), [])
            for i in range(m) for k in range(4)]


def echelon(M, rhs=None):
    A = [list(map(F, row)) + ([] if rhs is None else [F(rhs[i])])
         for i, row in enumerate(M)]
    det, rank, n = F(1), 0, len(A)
    assert all(len(row) == n for row in M)
    for j in range(n):
        p = next((i for i in range(rank, n) if A[i][j]), None)
        if p is None:
            det = F(0)
            continue
        if p != rank:
            A[p], A[rank] = A[rank], A[p]
            det = -det
        d = A[rank][j]
        det *= d
        A[rank] = [x/d for x in A[rank]]
        for i in range(n):
            if i != rank and A[i][j]:
                x = A[i][j]
                A[i] = [y-x*z for y, z in zip(A[i], A[rank])]
        rank += 1
    if rhs is not None:
        assert rank == n
        return tuple(row[-1] for row in A)
    return rank, det


def check(groups, expected_polynomial, m, start):
    terms = sum(groups, [])
    H, K = (hankel(terms, m, start+t) for t in [0, 1])
    rank, det = echelon(H)
    assert rank == 4*m and det
    assert echelon(hankel(terms, m+1, start))[0] == 4*m
    # Identify the whole monic characteristic polynomial by interpolation.
    for t in range(-2*m, 2*m+1):
        M = [add(scale(t, row), scale(-1, row1)) for row, row1 in zip(H, K)]
        assert echelon(M)[1] == det * expected_polynomial(t)
    # T=K H^{-1}. Check the extrapolation without using any later sample.
    state = tuple(row[0] for row in H)
    for t in range(3*m+2):
        assert state[:4] == stream(terms, start+t)
        state = mv(K, echelon(H, state))
    print(f"m={m}, start={start}, rank(H_m)=rank(H_(m+1))={4*m}, "
          f"characteristic polynomial and {3*m+2} shifts exact")


if __name__ == "__main__":
    one, i, j, k = (tuple(int(a == b) for a in range(4)) for b in range(4))
    # Each class has norm 5. A real, two circular and one noncircular class.
    groups = [[(scale(5, one), (-2, -1, -1, 0))],
              [((3, 4, 0, 0), j)], [((4, 0, 0, 3), add(one, i))],
              [(scale(5*s, i), scale(F(1, 2), add(one, scale(-2*s, k))))
               for s in (1, -1)]]
    assert stream(sum(groups, []), 0) == (0, 0, 0, 0)
    assert stream(groups[-1], 0) == one and stream(groups[-1], 1) == scale(10, j)
    polynomial = lambda t: ((t-5)**4 * (t*t-6*t+25)**2 *
                            (t*t-8*t+25)**2 * (t*t+25)**4)
    for start in (0, 3):
        check(groups, polynomial, 5, start)
    # Same noncircular samples, two distinct sets of physical axes.
    pair1 = [(i, one), (j, scale(-1, one))]
    S = add(i, scale(-1, j))
    pair2 = [(scale(s, k), scale(F(-s, 2), mul(k, S))) for s in (1, -1)]
    assert all(stream(pair1, n) == stream(pair2, n) for n in range(12))
    check([pair1], lambda t: (t*t+1)**4, 2, 0)
    # Distinct formal axes but same twisted axis. The active class is circular.
    pair3 = [(i, one), (j, add(i, j))]
    single = [(i, add(one, i, j))]
    assert all(stream(pair3, n) == mul(add(one, i, j), power(i, n)) for n in range(12))
    assert stream(pair3, 1) != stream(single, 1)
    check([pair3], lambda t: (t*t+1)**2, 1, 0)
    # Real coefficients. Two different r-mode worlds agree for 2r-1 tags.
    for r in range(1, 6):
        nodes = range(1, 2*r+1)
        c = [F(1, prod(x-y for y in nodes if x != y)) for x in nodes]
        assert [sum(w*x**n for w, x in zip(c, nodes)) for n in range(2*r)] == [0]*(2*r-1)+[1]
    print("Alias, twisted collapse and sharp worst-case finite-order examples passed.")
