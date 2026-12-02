"""Read a discriminant -23 prime box from the level-23 eta product.

Only the independent --check path uses a primality test and cubic roots.
The calculated box is a positive rational number whose log is the raw score.
"""

import argparse
from fractions import Fraction
from itertools import permutations
from math import fsum, gcd, isqrt, log, log1p, prod, sqrt


CORNERS = ((1, -1, 0), (0, 1, 1), (-1, 0, -1))
PERMS = tuple(permutations(range(3)))
REFLECTION = (0, 2, 1)


def compose(g, h):
    """Apply h first and g second."""
    return tuple(g[i] for i in h)


def correlation(g):
    """Return -sum(outgoing * conjugate(incoming))/3, in Hamilton coordinates."""
    parts = [0, 0, 0, 0]
    for i, (a, b, c) in enumerate(CORNERS):
        d, e, f = CORNERS[g[i]]
        term = (a*d + b*e + c*f, b*f - c*e, c*d - a*f, a*e - b*d)
        for j, component in enumerate(term):
            parts[j] -= component
    assert all(x % 3 == 0 for x in parts)
    return tuple(x // 3 for x in parts)


def check_triangle():
    signatures = set()
    for g in PERMS:
        first = correlation(g)
        second = correlation(compose(g, REFLECTION))
        assert sum(v*v for v in (*first, *second)) == 4
        assert first[0] == 1 - sum(i == j for i, j in enumerate(g))
        signatures.add((first, second))
        for h in PERMS:
            inv = tuple(h.index(i) for i in range(3))
            inversions = sum(h[i] > h[j] for i in range(3) for j in range(i + 1, 3))
            sign = (-1)**inversions
            assert first[0] * correlation(h)[0] == (
                -correlation(compose(g, h))[0] - sign*correlation(compose(g, inv))[0])
    assert len(signatures) == 6


def pentagonal_terms(limit):
    yield 0, 1
    k = 1
    while k*(3*k - 1)//2 <= limit:
        for degree in (k*(3*k - 1)//2, k*(3*k + 1)//2):
            if degree <= limit:
                yield degree, (-1)**k
        k += 1


def eta_coefficients(limit):
    """Coefficients of q product (1-q^n)(1-q^(23n)) through degree limit."""
    data = [0] * (limit + 1)
    for j, sj in pentagonal_terms((limit - 1)//23):
        offset = 1 + 23*j
        for k, sk in pentagonal_terms(limit - offset):
            data[offset + k] += sj*sk
    return data


def log_derivative_factors(coeff):
    """R[n]=exp(b[n]), solved from sum_{d|n} a[d] b[n/d]=a[n] log(n)."""
    limit = len(coeff) - 1
    values = [Fraction(1)] + [Fraction(n)**coeff[n] for n in range(1, limit + 1)]
    for n in range(2, limit + 1):
        if values[n] == 1:
            continue
        for d in range(2, limit//n + 1):
            if coeff[d]:
                values[n*d] /= values[n]**coeff[d]
    return values


def moebius_prefix(limit):
    values = [0] * (limit + 1)
    values[1] = 1
    for k in range(1, limit + 1):
        for n in range(2*k, limit + 1, k):
            values[n] -= values[k]
    return values


def box_factors(limit, eta):
    """Compute the exact box and the four terms that remove even and triple powers."""
    ordinary = log_derivative_factors([0] + [1]*limit)
    residues = {n*n % 23 for n in range(1, 23)}
    mu = moebius_prefix(limit.bit_length() - 1)
    factors = [Fraction(1)] * (limit + 1)
    four_terms = [Fraction(1)] * (limit + 1)
    for n in range(2, limit + 1):
        if n % 23 == 0 or (eta[n] == 1 and ordinary[n] == 1):
            continue
        quadratic = ordinary[n] if n % 23 in residues else 1/ordinary[n]
        x, m = n, 1
        while x <= limit:
            divisor = gcd(m, 6)
            if divisor == 1:
                value = eta[n]
            elif divisor == 2:
                value = eta[n] * ordinary[n] / quadratic
            elif divisor == 3:
                value = ordinary[n] * quadratic
            else:
                value = ordinary[n]**2
            change = value**(-mu[m])
            factors[x] *= change
            if m in (1, 2, 3, 6):
                four_terms[x] *= change
            x *= n
            m += 1
    return factors, four_terms


def reference_factors(limit):
    """Independent integer check via the roots of X^3-X-1 modulo each prime."""
    values = [Fraction(1)] * (limit + 1)
    for p in range(2, limit + 1):
        if p == 23 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        roots = sum((x**3 - x - 1) % p == 0 for x in range(p))
        values[p] = Fraction(p)**(1 - roots)
    return values


def bounds(x):
    """Inclusive integer bounds for x/2 <= n < x, also at nonintegral x."""
    return -(-x.numerator // (2*x.denominator)), (x.numerator - 1)//x.denominator


def window_ratio(factors, x):
    lo, hi = bounds(x)
    return prod(factors[max(lo, 1):hi+1], start=Fraction(1))


def log_ratio(value):
    """Keep accuracy when a large rational is close to one."""
    n, d = value.numerator, value.denominator
    if d < 2*n and n < 2*d:
        return log1p((n - d)/d)
    return log(n) - log(d)


def window_volumes(factors, left, right):
    """Event positions, factors, and signs are exact. Printed integrals use floats."""
    events = {left: Fraction(1), right: Fraction(1)}
    for n, value in enumerate(factors):
        if value == 1:
            continue
        if left <= n < right:
            events[n] = events.get(n, Fraction(1)) * value
        if left <= 2*n < right:
            events[2*n] = events.get(2*n, Fraction(1)) / value
    cuts = sorted(events)
    ratio = window_ratio(factors, left)
    positive, negative, energy = [], [], []
    for a, b in zip(cuts, cuts[1:]):
        ratio *= events[a]
        score = log_ratio(ratio)
        x, y = float(a), float(b)
        # Integral of x^(-3/2) dx and x^(-2) dx, in stable difference form.
        weight = 2 * float(b - a) / (sqrt(x)*sqrt(y)*(sqrt(x)+sqrt(y)))
        (positive if ratio >= 1 else negative).append(abs(score)*weight)
        energy.append(score**2 * float(b - a) / (x*y))
    return fsum(positive), fsum(negative), fsum(energy)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoff", type=Fraction, nargs="*", default=[Fraction(60)])
    parser.add_argument("--check", type=int, metavar="N",
                        help="independently compare every coefficient through N")
    parser.add_argument("--window", type=Fraction, nargs=2, metavar=("X", "Y"),
                        help="integrate both cylinder sides on [log X,log Y]")
    args = parser.parse_args()
    if any(x < 2 for x in args.cutoff) or (args.check is not None and args.check < 2):
        parser.error("cutoffs and check limits must be at least 2")
    if args.window and not (2 <= args.window[0] < args.window[1]):
        parser.error("the window must satisfy 2 <= X < Y")
    cutoffs = args.cutoff + (args.window or [])
    limit = max(2, args.check or 0, *(bounds(x)[1] for x in cutoffs))
    eta = log_derivative_factors(eta_coefficients(limit))
    factors, four_terms = box_factors(limit, eta)
    if args.check:
        check_triangle()
        expected = reference_factors(args.check)
        if factors[:args.check + 1] != expected:
            index = next(i for i, v in enumerate(expected) if factors[i] != v)
            raise ArithmeticError(f"Coefficient mismatch at {index}")
        surviving = expected.copy()
        for p, value in enumerate(expected):
            if value == 1:
                continue
            power, exponent = p*p, 2
            while power <= args.check:
                if gcd(exponent, 6) == 1:
                    surviving[power] = value
                power, exponent = power*p, exponent + 1
        if four_terms[:args.check + 1] != surviving:
            index = next(i for i, v in enumerate(surviving) if four_terms[i] != v)
            raise ArithmeticError(f"Four-term coefficient mismatch at {index}")
        print(f"Six moves, 36 ordered pairs, and both sets of factors through {args.check} agree.")
    for x in args.cutoff:
        print(f"x={x}   exp(S(x))={window_ratio(factors, x)}")
    if args.window:
        left, right = args.window
        prime_powers = [1/r if n % 23 else Fraction(1) for n, r in enumerate(eta)]
        for name, sequence in (("prime box", factors), ("four terms", four_terms),
                               ("eta log derivative", prime_powers)):
            pos, neg, energy = window_volumes(sequence, left, right)
            print(f"{name} [{left},{right}]: positive={pos:.12g}  negative={neg:.12g}  "
                  f"smaller={min(pos, neg):.12g}  square integral={energy:.12g}")
        lo, hi = bounds(left)[0], bounds(right)[1]
        exceptional = [n for n in range(lo, hi + 1) if four_terms[n] != factors[n]]
        print(f"Four-term residual indices with possible support on the window: {exceptional}")


if __name__ == "__main__":
    main()
