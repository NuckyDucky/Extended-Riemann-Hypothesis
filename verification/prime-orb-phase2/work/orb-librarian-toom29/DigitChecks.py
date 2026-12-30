"""Exact, offline sanity checks. Python 3.9+, no dependencies."""
from fractions import Fraction
from math import prod, factorial
from time import perf_counter


def digits(x, d, B):
    q = abs(x)
    out = []
    for _ in range(d):
        q, r = divmod(q, B)
        out.append(-r if x < 0 else r)
    assert q == 0
    return out


def horner(a, z):
    y = 0
    for t in reversed(a):
        y = y*z + t
    return y


def scalar_tests():
    cases = points = edges = 0
    for d in range(2, 9):
        for s in (*range(9), 13, 24, 63, 128, 257):
            m = (s+d)//d
            B, R, L = 1 << m, 4*d, 1 << s
            xs = range(-L, L+1) if s <= 8 else sorted(
                {sg*t for sg in (-1, 1) for t in (0, 1, L, L-1, L//3, B-1, B) if t <= L})
            for x in xs:
                a = digits(x, d, B)
                # Independent extraction directly from the original magnitude.
                b = [((-1 if x < 0 else 1)*((abs(x) >> (m*j)) & (B-1)))
                     for j in range(d)]
                assert a == b and horner(a, B) == x
                cases += 1
                edges += abs(x) == L
                for z in range(-R, R+1):
                    y = horner(a, z)
                    assert y == sum(c*z**j for j, c in enumerate(b))
                    assert abs(y) <= B*(R+1)**(d-1) <= 1 << (m+4*d*d)
                    points += 1
    return cases, points, edges


def four_factors():
    d, s = 3, 8
    B = 1 << ((s+d)//d)
    rows = [(65,66,67,68), (-64,66,67,68), (64,64,64,64)]
    def value(z):
        terms = [prod(horner(digits(x,d,B), z) for x in row) for row in rows]
        assert terms[0] + terms[1] == prod(z*z+t for t in (2,3,4))
        return sum(terms)
    k = 4*(d-1)
    nodes = list(range(-k//2,k//2+1))
    ys = [value(z) for z in nodes]
    assert len(nodes) == 4*d-3 and B not in nodes
    # Finite differences, independent of any Lean interpolation implementation.
    diff = ys
    weight, result = Fraction(1), Fraction()
    for j in range(k+1):
        result += weight*diff[0]
        if j == k:
            assert diff == [factorial(k)]
        weight *= Fraction(B-nodes[0]-j, j+1)
        diff = [v-u for u,v in zip(diff,diff[1:])]
    assert result == value(B) == sum(prod(row) for row in rows)
    def vanishes(z):
        return prod(z-t for t in nodes[:-1])
    assert len(nodes[:-1]) == 4*d-4
    assert all(vanishes(z) == 0 for z in nodes[:-1])
    assert vanishes(B) != 0
    print(f"Nodes {nodes}, values {ys}")
    print(f"Exact value at B={B}: {result}. With one fewer node the vanishing product gives {vanishes(B)} at B.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required, omit -O.")
    start = perf_counter()
    count, points, edges = scalar_tests()
    print(f"{count} scalars including {edges} signed endpoints. {points} node evaluations.")
    four_factors()
    print(f"All checks passed in {perf_counter()-start:.4f} wall seconds.")
