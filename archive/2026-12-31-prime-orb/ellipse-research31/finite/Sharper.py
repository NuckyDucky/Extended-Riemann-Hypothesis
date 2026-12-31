"""Exact tests needed for the c >= 2 improvement in Sharper.md.

Only integer/Fraction operations enter these tests. No Lean results are read.
"""
from fractions import Fraction
from math import isqrt
import hashlib, json, pathlib


def row_test(c):
    # Running signed histogram of the symmetric layers |s| <= j,
    # multiplied by c.  The rows at s and -s have identical histograms.
    v = [0] * c
    maxnorm = 0
    for s in range(2*c):
        for k in range(c):
            w = 3*s + 8*k + (0 if s % 2 else 4)
            norm, err = divmod(w*w + 23*s*s, 16)
            if err:
                raise ArithmeticError((s, k, err))
            v[norm % c] += (-1 if s % 2 else 1) * (1 if s == 0 else 2)
        maxnorm = max(maxnorm, sum(map(abs, v)))
    if 25*maxnorm > 13*c*c:
        raise ArithmeticError((c, maxnorm))
    return Fraction(maxnorm, c*c)


def by_completed_squares(n):
    # Count roots in x of A(x,y)=n or B(x,y)=n by the discriminants
    # 4n-23y^2 and 8n-23y^2, counting repeated roots only once.
    v = 0
    for factor, denom, sign in [(4, 2, 1), (8, 4, -1)]:
        for y in range(1 + isqrt(factor*n//23)):
            delta = factor*n - 23*y*y
            d = isqrt(delta)
            if d*d != delta:
                continue
            v += sign * (1 if y == 0 else 2) * (
                int((d-y) % denom == 0) + int(d != 0 and (d+y) % denom == 0))
    if v % 2:
        raise ArithmeticError(n)
    return v//2


def prefix_test(a, c, last, unrestricted=False):
    v = [0]*c
    total = 0
    record = (Fraction(0), 0)
    for n in range(1, last+1):
        if unrestricted:
            total += abs(a[n])
        else:
            r = n % c
            total -= abs(v[r])
            v[r] += a[n]
            total += abs(v[r])
        if 2*total**2 > c*c*n:
            raise ArithmeticError((c, n, total))
        if total**2 * record[0].denominator > c*c*n * record[0].numerator:
            record = (Fraction(total**2, c*c*n), n)
    return record


if __name__ == "__main__":
    means = {c: row_test(c) for c in [2, *range(4, 64)]}
    a = [0] + [by_completed_squares(n) for n in range(1, 57501)]
    result = {c: prefix_test(a, c, 57500 if c == 3 else 1024)
              for c in range(2, 64)}
    unrestricted = prefix_test(a, 64, 1024, True)
    print(json.dumps({
        "script_sha": hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
        "max_layer_ratio": str(max(means.values())),
        "layer_maximizers": [c for c, v in means.items() if v == max(means.values())],
        "layers_checked": sum(2*c for c in means),
        "checks": 62*1024 + 57500,
        "max_squared_ratio_with_first_cutoff": result,
        "c_ge_64_unrestricted_squared_ratio_at_first_cutoff": unrestricted
    }, default=str, indent=2))
