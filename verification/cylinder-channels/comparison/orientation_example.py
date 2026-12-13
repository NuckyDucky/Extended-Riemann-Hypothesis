"""Finite illustrative sample for OrientedPrimeTable.lean and OrientedLift.lean.

The powers and directions are inputs, independent of any field or scale.
All pass/fail decisions use integers. Logs only cross-check the cost.
"""
from math import fsum, isclose, log, prod

# (prime, exponent, right turn). The zero exponent tests an inactive row.
SAMPLE = ((3, 2, True), (5, 1, False), (7, 0, True))


def oriented(rows):
    """Return the first row of the symmetric matrix [[x, y], [y, x]]."""
    right = prod(p**a for p, a, tag in rows if tag)
    left = prod(p**a for p, a, tag in rows if not tag)
    return (right + left) // 2, (left - right) // 2


def killed(x, y, right, modulus):
    """Test both coordinates of the image of (1, -1) or (1, 1)."""
    sign = -1 if right else 1
    return (x + sign*y) % modulus == 0 and (y + sign*x) % modulus == 0


def lift(rows, x, y):
    return all((x - y if right else x + y) % (p**a) == 0 for p, a, right in rows)


def passes(rows, x, y, limit):
    # Strict log |det| < log limit, with the zero determinant excluded.
    return lift(rows, x, y) and 0 < abs(x*x - y*y) < limit


def self_test():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the sample checks")
    swapped = tuple((p, a, not right) for p, a, right in SAMPLE)
    for rows, expected in ((SAMPLE, (7, -2)), (swapped, (7, 2))):
        x, y = oriented(rows)
        assert (x, y) == expected
        det = x*x - y*y
        assert det == prod(p**a for p, a, _ in rows) == 45
        assert abs(x) + abs(y) == max(x - y, x + y) == 9
        bill = fsum(a * log(p) for p, a, _ in rows)
        assert isclose(bill, log(det), rel_tol=0, abs_tol=1e-14)
        for p, a, right in rows:
            assert killed(x, y, right, p) == (a > 0)
            assert not killed(x, y, not right, p)
            assert killed(x, y, right, p**a)
            assert not killed(x, y, right, p**(a + 1))
        assert not any(killed(x, y, right, 11) for right in (True, False))
        assert passes(rows, x, y, 46)
        assert not passes(rows, x, y, 45)
        assert not passes(rows, x, -y, 46)  # Same determinant, wrong signs.
        assert not passes(rows, 0, 0, 46)

    # A second lift has 9 | 19 - 1 and 5 | 19 + 1. It costs eight times
    # the minimum in determinant, so it misses the same strict bound.
    assert lift(SAMPLE, 19, 1) and 19**2 - 1 == 8 * 45
    assert not passes(SAMPLE, 19, 1, 46)
    assert passes(SAMPLE, 19, 1, 361)


def main():
    self_test()
    x, y = oriented(SAMPLE)
    print("Finite illustrative sample with 3^2 right, 5 left and 7^0 inactive")
    print(f"M = [[{x}, {y}], [{y}, {x}]], det M = {x*x - y*y}")
    print("M kills (1, -1) modulo 9 and (1, 1) modulo 5")
    print("Reversing both turns changes y to 2 and keeps det M = 45")
    print(f"2 log 3 + log 5 = log 45, approximately {log(45):.12f}")
    print("The minimum passes below log 46 and fails at equality with log 45")
    print("The lift (19, 1) has determinant 360 and fails below log 46")


if __name__ == "__main__":
    main()
