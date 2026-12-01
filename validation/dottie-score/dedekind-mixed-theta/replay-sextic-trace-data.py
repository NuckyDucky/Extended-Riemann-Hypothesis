"""Independent integer check of the sextic prime-window formulas, using Python 3."""

from fractions import Fraction
from math import gcd, isqrt, lcm, prod


def check_weight_one_coefficients(roots, limit):
    """Expand q * product((1-q^n)(1-q^(23n))) through q^limit.

    Dokchitser and Dokchitser, Identifying Frobenius elements in Galois
    groups, p. 1327, identify its unramified prime coefficients.
    """
    coefficients = [1] + [0] * (limit - 1)
    # Work before the initial q shift; descending degree keeps each factor linear.
    for step in (1, 23):
        for exponent in range(step, limit, step):
            for degree in range(limit - 1, exponent - 1, -1):
                coefficients[degree] -= coefficients[degree - exponent]
    count = 0
    for p, root_count in roots.items():
        if p != 23:
            assert coefficients[p - 1] == root_count - 1, p
            count += 1
    return count


def check_weighted_mass(roots, limit):
    """Compare coefficients of log(p) exactly, including at both ramp endpoints."""
    half = Fraction(1, 2)
    cutoffs = {Fraction(1), Fraction(limit, 2)}
    for event in (2, 3, 23, 101, 193, 264, 265, 529):
        for center in (Fraction(event), Fraction(event, 2)):
            for offset in (Fraction(-1, 64), Fraction(0), Fraction(1, 64)):
                if 1 <= center + offset <= Fraction(limit, 2):
                    cutoffs.add(center + offset)
    comparisons = 0
    for x in sorted(cutoffs):
        end = int(2 * x)
        # This is the index weight in TwoCutoffRamp.lean, including n=0.
        weights = [min(half, max(0, x / max(1, n) - half)) for n in range(end + 2)]
        suffix = Fraction(0)
        for n in range(end, -1, -1):
            difference = weights[n] - weights[n + 1]
            assert difference >= 0, (x, n)
            suffix += difference
            if n not in roots:
                continue
            # Splitting in Q(sqrt(-23)) via the quadratic symbol. The prime
            # 2 splits since -23 = 1 mod 8; the ramified prime 23 is excluded.
            base_split = n == 2 or (n != 23 and pow(-23, (n - 1) // 2, n) == 1)
            completely_split = roots[n] == 3
            direct = half if n <= x else x / n - half
            assert suffix * (roots[n] == 0) == direct * (int(base_split) - int(completely_split)), (x, n)
            comparisons += 1
        assert suffix == half, x
    return len(cutoffs), comparisons


def check(limit=2048):
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    primes = [p for p in range(2, limit + 1)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    roots = {p: sum((r**3 - r - 1) % p == 0 for r in range(p)) for p in primes}
    if limit >= 23:
        assert roots[3] == 0 and roots[23] == 2
    # Reduce successive powers of N modulo N^3 - 3N^2 - 23. The traces of
    # 1, N, N^2 are 3, 3, 9. This avoids using the implemented trace recurrence.
    a, b, c = 0, 1, 0
    numerators = []
    denominator = common = 1
    split_common = 1
    denominators = [1]
    three_cycle_prefixes = [1]
    split_prefixes = [1]
    shell_count = 0
    literal_checks = 0
    discrepancies = {}
    for m in range(1, limit + 1):
        a, b, c = 23 * c, a, b + 3 * c
        numerator = 3 * a + 3 * b + 9 * c
        numerators.append(numerator)
        if m in roots and m not in (3, 23):
            assert (numerator % m == 0) == (roots[m] == 0), m
            assert (numerator % m == 9 % m) == (roots[m] == 3), m
        enlarged = lcm(denominator, m)
        common = gcd(common * (enlarged // denominator), numerator * (enlarged // m))
        split_numerator = 1 if m in (3, 23) else numerator + 9 * (m - 1)
        split_common = gcd(split_common * (enlarged // denominator), split_numerator * (enlarged // m))
        denominator = enlarged
        denominators.append(enlarged)
        assert common > 0 and denominator % common == 0, m
        if m in (1, 2, 3, 23, 100, 200, 528, 529, 530, 1000, 2000, limit):
            literal = gcd(denominator, *(denominator // n * t for n, t in enumerate(numerators, 1)))
            assert literal == common, m
            literal_checks += 1
        upper = [p for p in primes if m < 2 * p and p <= m]
        divisor = gcd(common, denominators[m // 2] ** 2)
        exact_shell = common // divisor
        assert exact_shell == prod(p for p in upper if roots[p] == 0), m
        split_shell = split_common // gcd(split_common, denominators[m // 2] ** 2)
        assert split_shell == prod(p for p in upper if roots[p] == 3), m
        prefix = exact_shell * three_cycle_prefixes[m // 2]
        assert prefix == three_cycle_prefixes[-1] * (m if roots.get(m) == 0 else 1), m
        three_cycle_prefixes.append(prefix)
        base_split = m in roots and (m == 2 or
            (m != 23 and pow(-23, (m - 1) // 2, m) == 1))
        split_prefixes.append(split_prefixes[-1] * (m if base_split else 1))
        base_shell = split_prefixes[m] // split_prefixes[m // 2]
        # The two archived signs give +log(p) for a three-cycle and -2log(p)
        # for complete splitting. Compare rational products before taking logs.
        signed_ratio = Fraction(exact_shell ** 3, base_shell ** 2)
        assert signed_ratio == Fraction(exact_shell, split_shell ** 2), m
        from_roots = Fraction(prod(p for p in upper if roots[p] == 0),
                              prod(p for p in upper if roots[p] == 3) ** 2)
        assert signed_ratio == from_roots, m
        if m == 61:
            assert signed_ratio == Fraction(31 * 41 * 47, 59 ** 2)
        if m == 62:
            assert signed_ratio == Fraction(41 * 47, 59 ** 2)
        for p in upper:
            if p not in (3, 23):
                assert (common % p == 0) == (roots[p] == 0), (m, p)
                assert common % (p * p) != 0, (m, p)
                shell_count += 1
        if m == 200:
            assert common == 78 * prod([127, 131, 139, 151, 163, 179, 193, 197])
        if m >= 529:
            product = prod(p for p in upper if roots[p] == 0)
            extra, rem = divmod(common, product)
            assert rem == 0 and 1 <= extra <= m ** isqrt(m), m
            assert all(extra % p for p in primes if isqrt(m) < p <= m), m
            if m in (529, 1000, 2000):
                discrepancies[m] = extra
    print(f"Cutoffs 1 through {limit}, {len(primes)} primes, {shell_count} good-prime shell memberships checked.")
    print(f"The incremental gcd matched the defining common-denominator gcd at {literal_checks} cutoffs.")
    print(f"Both extracted prime products, the halved prefix, and the signed ratio matched at cutoffs 1 through {limit}.")
    print(f"Exact ratios of the common integer to the three-cycle shell product: {discrepancies}")
    cutoffs, coefficients = check_weighted_mass(roots, limit)
    print(f"Weighted audit: {coefficients} exact log-prime coefficients at {cutoffs} rational cutoffs.")
    matches = check_weight_one_coefficients(roots, limit)
    print(f"Level-23 weight-one form: all {matches} unramified prime coefficients matched the cubic.")


if __name__ == "__main__":
    check()
