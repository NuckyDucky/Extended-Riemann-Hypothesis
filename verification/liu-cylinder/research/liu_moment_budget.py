"""Exact arithmetic checks for QuarticModel.LiuMoments.

Polynomial coefficients run from low to high. No external data or floating
point is used. This does not compute or certify the archived moment table.
"""
from fractions import Fraction as Q
from math import factorial

S = 1 << 64
RADIUS = {12: Q(67, 2048), 11: Q(1, 32)}


def linear(poly, a, b):
    """Multiply a polynomial by a + b*x."""
    out = [Q(0)] * (len(poly) + 1)
    for j, coeff in enumerate(poly):
        out[j] += a * coeff
        out[j + 1] += b * coeff
    return out


def nodal(k):
    if k not in RADIUS:
        raise ValueError("expected 11 or 12 moments")
    h, degree = (Q(11), 12) if k == 12 else (Q(53, 5), 10)
    prev, curr = [Q(1)], [Q(-1), 1 / h]
    for _ in range(1, degree):
        nxt = linear(curr, -2, 2 / h)
        for j, coeff in enumerate(prev):
            nxt[j] -= coeff
        prev, curr = curr, nxt
    if k == 11:
        curr = linear(curr, -2 * h, 1)
    assert len(curr) == k + 1 and curr[k] == 2 ** (degree - 1) / h**degree
    return curr


def remainder(p, q):
    """Exact Euclidean division checked by multiplication."""
    r = list(p)
    quotient = [Q(0)] * (len(p) - len(q) + 1)
    for j in reversed(range(len(quotient))):
        quotient[j] = r.pop() / q[-1]
        for i, x in enumerate(q[:-1]):
            r[i + j] -= x * quotient[j]
    rebuilt = r + [Q(0)] * len(quotient)
    for j, y in enumerate(quotient):
        for i, x in enumerate(q):
            rebuilt[i + j] += x * y
    assert rebuilt == p
    return r


def finite_weights(k, dr, di, terms=36):
    """Coefficients for the normalized signed moments M_j / 32^j."""
    if not all(isinstance(x, (int, Q)) for x in (dr, di)):
        raise TypeError("offsets must be integers or fractions")
    q = nodal(k)
    if dr * dr + di * di > RADIUS[k] ** 2:
        raise ValueError("offset outside the proved disk")
    if terms < k:
        raise ValueError("too few Taylor terms")
    # Real and imaginary parts of (-d)^j / j!.
    re, im = [Q(1)], [Q(0)]
    for j in range(1, terms):
        x, y = re[-1], im[-1]
        re.append((-dr * x + di * y) / j)
        im.append((-dr * y - di * x) / j)
    r, i = remainder(re, q), remainder(im, q)
    return [(r[j] * (-32) ** j * factorial(j), i[j] * (-32) ** j * factorial(j))
            for j in range(k)]


def nearest(x):
    # A half-tick rounds toward +infinity, including negative inputs.
    return (x * S + Q(1, 2)) // 1


def weight_ticks(k, dr, di):
    """LiuMomentWeights.twelveWeightTicks or elevenWeightTicks."""
    return [(nearest(x), nearest(y)) for x, y in finite_weights(k, dr, di)]


def integer_dot(m, w):
    """Exact signed products and sums followed by two floor divisions."""
    if len(w) not in RADIUS or len(m) < len(w):
        raise ValueError("inconsistent slot counts")
    real, imag = 0, 0
    for (a, b), (c, d) in zip(m, w):
        if not all(isinstance(x, int) for x in (a, b, c, d)):
            raise TypeError("inputs must be integer ticks")
        real += a * c - b * d
        imag += a * d + b * c
    return real // S, imag // S


def accumulate(fine_terms):
    """Sum 96-bit terms and round once to 64 fractional bits."""
    re = im = 0
    for a, b in fine_terms:
        if not isinstance(a, int) or not isinstance(b, int):
            raise TypeError("expected 96-bit fractional ticks as integers")
        re += a
        im += b
    return (re + 2**31) // 2**32, (im + 2**31) // 2**32


def check_budgets():
    assert 1442840576 <= 2**31
    assert 2**31 * Q(2, 2**96) + Q(1, S) == Q(2, S)
    assert accumulate([]) == (0, 0)
    assert accumulate([(2**31, -2**31)]) == (1, 0)
    assert accumulate([(-2**31, 2**31), (-1, -1)]) == (-1, 0)
    assert accumulate([(2**30, -2**30)] * 3) == (1, -1)
    # Archived radius, a rational exponential majorant, and local Liu case.
    r = RADIUS[12]
    x = 22 * r
    exp_upper = sum(x**j / factorial(j) for j in range(16)) + (
        x**16 / factorial(16) / (1 - x / 17))
    assert exp_upper <= Q(2054, 1000)
    assert 76000 * Q(2054, 1000) * (11 * r)**12 / (
        2**11 * factorial(12)) < Q(751, 10**15)
    assert 50 * Q(27, 256)**14 / (2**13 * factorial(14)) < Q(148, 10**29)
    assert 32**2 + 4**2 <= 33**2 and Q(31 + 33, 2048) == RADIUS[11]
    assert 190000 * 2 * RADIUS[11]**11 * Q(53, 5)**10 / (
        2**9 * factorial(11)) < Q(925, 10**14)
    # Error when replacing the exact interpolant by a polynomial remainder.
    assert (32 * r)**12 * 3 / factorial(24) <= Q(1, S)
    e = Q(2, S)
    for k, raw, bound in ((12, Q(751, 10**15), Q(850, 10**15)),
                          (11, Q(925, 10**14), Q(935, 10**14))):
        assert raw + k * (e * 8 + (76000 + e) * e) + e < bound


def check_weights():
    assert nearest(Q(-1, 2*S)) == 0 and nearest(Q(-3, 2*S)) == -1
    assert nearest(Q(1, 2*S)) == 1
    for k in RADIUS:
        zero = weight_ticks(k, 0, 0)
        assert zero == [(S, 0)] + [(0, 0)] * (k - 1)
        assert integer_dot([(-7, 3)] * k, zero) == (-7, 3)
        # Cardinal circle offsets and their reflected offsets about the same center.
        offsets = {(Q(sign * (32 + a), 2048), Q(-4 + b, 2048))
                   for a, b in ((31, 0), (-31, 0), (0, 31), (0, -31))
                   for sign in (1, -1)}
        offsets.update(((RADIUS[k], Q(0)), (Q(0), RADIUS[k])))
        for dr, di in sorted(offsets):
            weights = finite_weights(k, dr, di)
            longer = finite_weights(k, dr, di, 48)
            ticks = weight_ticks(k, dr, di)
            assert finite_weights(k, dr, -di) == [(x, -y) for x, y in weights]
            for (x, y), (u, v), (a, b) in zip(weights, longer, ticks):
                # The longer series is a regression test, not the error proof.
                assert abs(x - u) + abs(y - v) <= Q(1, S)
                assert abs(x*S - a) + abs(y*S - b) <= 1
                assert abs(u*S - a) + abs(v*S - b) <= 2
    # Same negative division and slot tests as the Lean examples.
    assert integer_dot([(j+1, -j-3) for j in range(12)], [(1, -2)] * 12) == (-1, -1)
    sentinel = [(0, 0)] * 11 + [(S, 0)]
    assert integer_dot(sentinel, [(1, 1)] * 11) == (0, 0)
    assert integer_dot(sentinel, [(1, 1)] * 12) == (1, 1)


def check_bin():
    def moments(a):
        return [sum(c * i**j for i, c in enumerate(a)) for j in range(5)]
    left = moments([1, 0, 6, 0, 1])
    right = moments([0, 4, 0, 4, 0])
    assert left[:4] == right[:4] and left[4] - right[4] == 24
    for w in range(51):
        for u in range(w+1):
            pred = 256*w*u**3 - 160*w**2*u**2 + 32*w**3*u - w**4
            assert abs(128*u**4 - pred) <= w**4


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O so the checks execute")
    check_budgets()
    check_weights()
    check_bin()
    print("PASS exact rational budgets, polynomial remainders and integer arithmetic")
    print("12 Dottie moments, interpolation < 7.51e-13")
    print("12 moments, raw error < 8.50e-13 including rounding under the input bound")
    print("11 moments, raw error < 9.35e-12 including rounding under the input bound")
    print("14 local moments, interpolation < 1.48e-27 assuming line mass <= 50")
    print("No archived moment table, completion evaluation or tails tested")
