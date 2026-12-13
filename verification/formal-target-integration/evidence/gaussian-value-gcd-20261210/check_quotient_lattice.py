"""Cross-check quotient cardinalities using maximal minors of the integer relation lattice."""
import itertools
import json
import math
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % k for k in range(2, math.isqrt(n) + 1))


def evaluate(f, t):
    value = 0
    for c in reversed(f):
        value = value * t + c
    return value


def reduced(f, modulus, coefficients):
    d = len(f) - 1
    a = list(coefficients) + [0] * max(0, d - len(coefficients))
    while len(a) > d:
        lead = a.pop()
        start = len(a) - d
        for j, c in enumerate(f[:-1]):
            a[start + j] -= lead * c
    return [v % modulus for v in a]


def multiply(f, modulus, a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return reduced(f, modulus, c)


def power(f, modulus, a, n):
    result = reduced(f, modulus, [1])
    while n:
        if n % 2:
            result = multiply(f, modulus, result, a)
        a = multiply(f, modulus, a, a)
        n //= 2
    return result


def det(matrix):
    if not matrix:
        return 1
    return sum((-1) ** j * c * det([r[:j] + r[j + 1:] for r in matrix[1:]])
               for j, c in enumerate(matrix[0]))


def cell(f, m, galois):
    d = len(f) - 1
    assert f[-1] == 1
    primes = [p for p in range(m // 2 + 1, m + 1) if prime(p)]
    modulus = math.prod(primes)
    exponent = math.prod(p - 1 for p in primes)
    x = reduced(f, modulus, [0, 1])
    one = reduced(f, modulus, [1])
    falling = one
    for j in range(m):
        falling = multiply(f, modulus, falling, reduced(f, modulus, [-j, 1]))
    squarefree = [(a - b) % modulus for a, b in zip(power(f, modulus, x, exponent + 1), x)]
    columns = [[modulus * int(i == j) for i in range(d)] for j in range(d)]
    for generator in (falling, squarefree):
        column = generator
        for _ in range(d):
            columns.append(column)
            column = multiply(f, modulus, x, column)
    minors = [det(list(cols)) for cols in itertools.combinations(columns, d)]
    index = math.gcd(*minors)
    roots = {p: [r for r in range(p) if evaluate(f, r) % p == 0] for p in primes}
    root_product = math.prod(p ** len(rs) for p, rs in roots.items())
    scalar = math.gcd(modulus, math.prod(abs(evaluate(f, j)) for j in range(m)))
    assert index == root_product
    assert scalar == math.prod(p for p, rs in roots.items() if rs)
    assert index % scalar == 0
    if galois:
        assert index == scalar ** d
        assert all(len(rs) in (0, d) for rs in roots.values())
    return dict(coefficients_ascending=f, cell=[m // 2, m], field_degree=d, galois=galois,
                cell_prime_modulus=modulus, cell_unit_exponent=exponent,
                relation_columns=columns, maximal_minors_checked=len(minors),
                lattice_index=index, primorial_value_gcd=scalar, roots_mod_cell_primes=roots,
                degree_power_equals_index=(index == scalar ** d))


def tower_case(lower_f, upper_f, m):
    lower = cell(lower_f, m, True)
    upper = cell(upper_f, m, True)
    scalar_lower, scalar_upper = [c["primorial_value_gcd"] for c in (lower, upper)]
    lower_only_primes = [p for p, roots in lower["roots_mod_cell_primes"].items()
                         if roots and not upper["roots_mod_cell_primes"][p]]
    upper_split_primes = [p for p, roots in upper["roots_mod_cell_primes"].items() if roots]
    lower_only = math.prod(lower_only_primes)
    assert scalar_lower == scalar_upper * lower_only
    assert lower_only > 1 and scalar_upper > 1
    assert math.gcd(lower_only, scalar_upper) == 1
    slope = (2 * lower_only * pow(lower_only, -1, scalar_upper) - 1) % scalar_lower
    assert all(slope % p == p - 1 for p in lower_only_primes)
    assert all(slope % p == 1 for p in upper_split_primes)
    assert (slope * slope - 1) % scalar_lower == 0
    assert (lower_only - scalar_upper) % 2 == 0
    a, b = (lower_only + scalar_upper) // 2, (lower_only - scalar_upper) // 2
    assert a + b == lower_only and a - b == scalar_upper
    samples = {(a + i, b + j) for i in range(-2, 3) for j in range(-2, 3)}
    samples.update((slope * y + scalar_lower * x, y) for x in range(-2, 3) for y in range(-2, 3))
    samples.update((a + lower_only * i, b - lower_only * i) for i in range(-3, 4))
    samples.update((a + scalar_upper * i, b + scalar_upper * i) for i in range(-3, 4))
    for x, y in samples:
        congruence = (x - slope * y) % scalar_lower == 0
        two_divisibilities = (x + y) % lower_only == 0 and (x - y) % scalar_upper == 0
        assert congruence == two_divisibilities
    return dict(cell=lower["cell"], lower=lower, upper=upper, lower_only_prime_product=lower_only,
                lower_only_primes=lower_only_primes, upper_split_primes=upper_split_primes,
                slope_mod_lower_gcd=slope, lattice_witness=[a, b], lattice_pairs_checked=len(samples),
                relative_log_ratio_numerator=scalar_lower ** lower["field_degree"],
                relative_log_ratio_denominator=scalar_upper ** upper["field_degree"])


if __name__ == "__main__":
    cases = [cell([-1, 1], 24, True), cell([-1, -1, 1], 84, True),
             cell([-1, -2, 1, 1], 140, True), cell([-1, -1, 0, 1], 140, False)]
    assert not cases[-1]["degree_power_equals_index"]
    # The upper generators are sqrt(2)+sqrt(3) and zeta_5, respectively.
    tower = tower_case([-2, 0, 1], [1, 0, -10, 0, 1], 240)
    cyclotomic = tower_case([-1, -1, 1], [1, 1, 1, 1, 1], 300)
    primes = list(cyclotomic["lower"]["roots_mod_cell_primes"])
    assert cyclotomic["lower_only_primes"] == [p for p in primes if p % 5 == 4]
    assert cyclotomic["upper_split_primes"] == [p for p in primes if p % 5 == 1]
    result = {"method": "The columns generate the modulus, falling remainder and cell squarefree polynomial ideals in the power basis of Z[X]/f. The gcd of all maximal minors gives the additive lattice index. Direct modular root enumeration and the scalar gcd of consecutive integral values are independent cross-checks.", "cases": cases, "galois_tower": tower, "fifth_cyclotomic_tower": cyclotomic}
    dest = Path(__file__).with_name("quotient-lattice-cases.json")
    dest.write_bytes((json.dumps(result, indent=2) + "\n").encode("utf-8"))
    for c in cases:
        print(c["coefficients_ascending"], c["cell"], c["primorial_value_gcd"], c["lattice_index"], c["degree_power_equals_index"], flush=True)
