"""Run the joint matrix on two cubics using exact rational arithmetic.

No external packages. This example illustrates the finite identities in
RecoveryMatrix, RecoveryJoint and RecoveryPacket. It does not approximate
roots or certify a zeta zero.
"""
from fractions import Fraction as F
from math import prod


Q = ((1, 1, 1, -1), (1, -1, 1, 1), (1, 1, -1, 1), (1, -1, -1, -1))
A = ((1, 1, -2), (1, -1, 0), (1, 1, 1))
M = tuple(tuple(x * y for x in q for y in a) for q in Q for a in A)
DUAL = tuple(tuple(F((1, 3, 2)[i % 3] * entry, 24) for entry in row)
             for i, row in enumerate(M))
TOP, BASE = 2, 5  # two distinct turn slots in residue-major order


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def nodes(k):
    return tuple(F(-1, i) for i in range(1, k + 2))


def last_row(k):
    """Leading coefficients of the Lagrange basis polynomials."""
    x = nodes(k)
    return tuple(1 / prod((a - b for b in x if a != b), start=F(1)) for a in x)


def packet(u, v, k, n):
    """Row i of the array carries both samples at index (i+1)n."""
    return tuple(tuple(u(m) * x + v(m) * y for x, y in zip(M[TOP], M[BASE], strict=True))
                 for m in range(n, (k + 2) * n, n))


def read(rows, n, slot):
    k = len(rows) - 1
    return n**k * dot(last_row(k), [dot(DUAL[slot], r) for r in rows])


def cubic(coeffs, n):
    return sum(c * F(-1, n)**j for j, c in enumerate(coeffs))


def check():
    for i, dual in enumerate(DUAL):
        for j, basis in enumerate(M):
            assert dot(dual, basis) == int(i == j)
    for k in range(9):
        for j in range(k + 1):
            assert dot(last_row(k), [x**j for x in nodes(k)]) == int(j == k)
    assert last_row(1) == (-2, 2)
    assert last_row(2) == (3, -12, 9)

    def u(n):
        return cubic((3, 2, 5, 7), n)

    def v(n):
        return cubic((2, -3, 11, -5), n)

    print("All 144 cylinder pairings and inverse rows through order 8 passed.")
    print("     n     top coefficient     base coefficient")
    for n in (8, 16, 32, 64, 128, 256):
        rows = packet(u, v, 2, n)
        a, b = read(rows, n, TOP), read(rows, n, BASE)
        assert a == 5 - F(77, 6 * n) and b == 11 + F(55, 6 * n)
        assert read(packet(u, v, 3, n), n, TOP) == 7
        assert read(packet(u, v, 3, n), n, BASE) == -5
        assert all(read(rows, n, j) == 0 for j in range(12) if j not in (TOP, BASE))
        print(f"{n:6d} {str(a):>19} {str(b):>20}")
    print("The exact quadratic coefficients are 5 and 11.")
    print("The cubic coefficients 7 and -5 are recovered exactly at every tested n.")


if __name__ == "__main__":
    check()
