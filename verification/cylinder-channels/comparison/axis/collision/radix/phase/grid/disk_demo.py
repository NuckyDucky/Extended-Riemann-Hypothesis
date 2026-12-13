"""Recover two polynomials from one finite array, using fractions throughout.

Run with Python 3.10 or newer. The grid certificate gives an upper bound
on the least admissible stage. No ideal sums or zeta zeros are evaluated.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'recovery'))
from packet_demo import TOP, BASE, packet, read, cubic


def certificate(k):
    """Find a sufficient dyadic sample index by integer comparisons."""
    if not isinstance(k, int) or k < 0:
        raise ValueError("The order must be a nonnegative integer.")
    # For m = j+1 the inverse row budget is m^(4m+1) exp(m).
    high = sum(3**m * m**(4*m + 1) * k**(m - 1) for m in range(1, k + 2))
    # bit_length ensures n > 2^(k+1) high, including equality at a power of two.
    ell = (2**(k + 1) * high).bit_length()
    while 2**ell < max(ell * (k + 1), k + 8):
        ell += 1
    n = 2**ell
    # n >= ell*(k+1) yields n^(j+1) <= 2^n for each j <= k.
    assert n >= k + 8 and n >= ell * (k + 1)
    assert F(2 * high, n) < F(1, 2**k)
    return n


def decode(rows, n, slot):
    """Each coefficient uses a different prefix of the very same array."""
    return tuple(read(rows[:j+1], n, slot) for j in range(len(rows)))


def evaluate(coeffs, offset):
    return sum(c * offset**j for j, c in enumerate(coeffs))


def main():
    top, base = (3, 2, 5, 7), (2, -3, 11, -5)
    for k, ell in enumerate((3, 15, 31, 50, 70, 92, 116, 140, 165)):
        n = certificate(k)
        assert n == 2**ell  # the nine certificates in Dyadic.examples
        rows = packet(lambda m: cubic(top, m), lambda m: cubic(base, m), k, n)
        assert len(rows) == k + 1 and all(len(r) == 12 for r in rows)
        a, b = decode(rows, n, TOP), decode(rows, n, BASE)
        assert all(all(x == 0 for x in decode(rows, n, other))
                   for other in range(12) if other not in (TOP, BASE))
        if k >= 3:
            assert a[3] == 7 and b[3] == -5 and not any(a[4:] + b[4:])
            assert a[2] == 5 - F(77, 6*n) and b[2] == 11 + F(55, 6*n)
        # On |s-1| <= 1 each monomial has absolute value <= 1.
        def distance(c, d):
            return sum(abs((c[i] if i < len(c) else 0) - (d[i] if i < len(d) else 0))
                       for i in range(max(len(c), len(d))))

        error = distance(a, top) + distance(b, base)
        # Test the same pair at the two endpoints and an interior point.
        for z in (F(-1), F(1), F(-3, 4)):
            assert (abs(evaluate(a, z) - evaluate(top, z))
                    + abs(evaluate(b, z) - evaluate(base, z))) <= error
        if k >= 3:
            assert error <= F(1, 2**k)
        if k == 3:
            assert error < F(46, 10**15)
        print(f"k={k}, n=2^{n.bit_length()-1}, entries={12*(k+1)}, "
              f"combined unit disk bound (rounded) {float(error):.5g}")


if __name__ == "__main__":
    main()
