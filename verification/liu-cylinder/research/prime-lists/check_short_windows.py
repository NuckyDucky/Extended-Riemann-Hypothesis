"""Finite checks for ShortWindows.md and RelativeJoins.md (standard library).

Exact rational bounds test the twist majorants. A separate numerical replay
tests the relative factors on individual clipped cells. No zeros are inputs.
"""
from fractions import Fraction as Q
from math import factorial, fsum, isclose, isqrt, log, sqrt


def chi(d, n):
    c3 = (0, 1, -1)[n % 3]
    c4 = (0, 1, 0, -1)[n % 4]
    return {1: 1, 3: c3, 4: c4, 12: c3 * c4}[d]


def twists():
    # Euler's generalized pentagonal exponents. The gaps at m >= 5
    # alternate between m and 2m+1.
    pent = [0] + [m * (3 * m + s) // 2 for m in range(1, 7) for s in (-1, 1)]
    assert pent[:11] == [0, 1, 2, 5, 7, 12, 15, 22, 26, 35, 40]
    assert [j for j in pent[1:9] if chi(12, 1 + j)] == [12, 22]
    assert all(chi(d, n) <= 0 for d in (3, 4) for n in (2, 3))

    def major(x):
        return sum(x**j for j in pent[:9]) + x**35 / (1 - x**5)

    # pi > 3.14, sqrt(23) < 4.8 and exp(x) >= sum_{i=0}^4 x^i/i!.
    for d, q in ((3, Q(73, 100)), (4, Q(73, 100)), (12, Q(9, 10))):
        x = 2 * Q(314, 100) / (d * Q(48, 10))
        assert q * sum(x**i / factorial(i) for i in range(5)) > 1
        for a in range(1, d):
            if chi(d, a):
                b = pow(a, -1, d)
                assert (23 * a * b + 1) % d == 0 and chi(d, a) == chi(d, b)
        assert pow(d, 11, 23) == 1
        if d == 12:
            err = q**12 + q**22 + q**35 / (1 - q**5) + major(q) * (major(q**23) - 1)
            assert err < Q(876, 1000)
        else:
            err = major(q) * major(q**23) - 1 - q - q**2
            assert err < Q(4, 10)
        print(f"d={d:2d}  exact check passed, majorant {float(err):.9f}")


def primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            for k in range(p * p, limit + 1, p):
                sieve[k] = 0
    return [p for p in range(2, limit + 1) if sieve[p]]


def cells():
    # Factor by counting roots directly, independent of the fast splitter.
    bound = 4096
    weights = {}
    for p in primes(bound):
        if p == 23:
            continue
        roots = sum((x**3 - x - 1) % p == 0 for x in range(p))
        c = {3: -2, 1: 0, 0: 1}[roots]
        split_f = int(p == 2 or pow(-23, (p - 1) // 2, p) == 1)
        split_w = int(roots == 3)
        assert 2 * c == 2 * split_f - 6 * split_w
        # At unramified powers check both the quotient traces and
        # the four-twist sum. Filtering p instead of p^j fails here.
        if p > 3:
            order = {3: 1, 1: 2, 0: 3}[roots]
            for j in range(1, 13):
                cycle = -2 if j % order == 0 else c
                twists_sum = sum(chi(d, p)**j for d in (1, 3, 4, 12))
                b = int(pow(p, j, 12) == 1 and (split_f or j % 2 == 0))
                l = int(pow(p, j, 12) == 1 and j % order == 0)
                assert 2 * cycle * twists_sum == 8 * b - 24 * l
        weights[p] = (c, split_f, split_w, 8 * c * int(p % 12 == 1))
    assert weights[59][0] == -2 and weights[59][3] == 0
    assert weights[829][0] == -2 and weights[829][3] == -16
    rows = [[], [], []]
    for m in range(51, bound):
        a = max(51.25, m)
        b = min(bound - 0.125, m + 1)
        width = 2 * (1 / sqrt(a) - 1 / sqrt(b))
        shell = [p for p in weights if m < 2 * p and p <= m]
        raw, f, w, restricted = (
            fsum(weights[p][j] * log(p) for p in shell) for j in range(4)
        )
        baseline = m - m // 2
        full = baseline - 6 * w
        assert isclose(full, baseline - 2 * f + 2 * raw, abs_tol=2e-12)
        for row, score in zip(rows, (raw, full, restricted)):
            row.append(score * width)
    for name, row in zip(("raw", "centered", "restricted"), rows):
        pos = fsum(max(x, 0) for x in row)
        neg = fsum(max(-x, 0) for x in row)
        net = max(fsum(row), 0)
        join = (fsum(map(abs, row)) - abs(fsum(row))) / 2
        assert isclose(join, min(pos, neg), abs_tol=1e-12)
        assert isclose(pos, join + net, abs_tol=1e-12)
        print(f"{name:10s}  P={pos:.8f}  N={neg:.8f}  J={join:.8f}  R={net:.8f}")


def chords():
    # Exact checks of the endpoint interpolation, including a hinge
    # at the left endpoint, in the interior and at the right endpoint.
    for a in range(1, 21):
        for b in range(a + 1, 2 * a + 1):
            u, v = a**4, b**4
            assert v - u <= 15 * a**3 * (b - a)
            for i in range(9):
                x = (8 - i) * u + i * v  # eight times the interior point
                for p in (u - 1, u, (u + v) // 2, v, v + 1):
                    assert max(x - 8 * p, 0) <= (8 - i) * max(u - p, 0) + i * max(v - p, 0)
                # The envelope divided by a^6, then the threshold shift.
                envelope = Q((x - 8 * u) * (8 * v - x), 64 * 12 * a**6)
                assert envelope + Q(1, 6) <= 5 * (b - a)**2
    print("Fourth-power chords passed for 210 pairs of endpoints.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run without -O so that assertions are checked.")
    twists()
    cells()
    chords()
