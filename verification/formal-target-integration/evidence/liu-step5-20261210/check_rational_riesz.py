"""Certified finite accuracy test for a(n) = 1_{n=1 mod 12} Lambda(n)."""
from fractions import Fraction
from functools import lru_cache
import json
from math import ceil, floor, isqrt
from pathlib import Path

SCALE = 10**12
TERMS = 16
KAPPA = Fraction(1, 4)


def log_ratio_bounds(x):
    # For x in [1,2], the positive atanh series has a geometric tail with ratio at most 1/9.
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    power = z
    total = Fraction(0)
    for j in range(TERMS):
        total += 2 * power / (2 * j + 1)
        power *= z * z
    return total, total + 2 * power / ((2 * TERMS + 1) * (1 - z * z))


@lru_cache(maxsize=None)
def log_bounds(n):
    assert n >= 1
    k = n.bit_length() - 1
    lo, hi = log_ratio_bounds(Fraction(n, 2**k))
    two_lo, two_hi = log_ratio_bounds(Fraction(2))
    return floor(SCALE * (k*two_lo + lo)), ceil(SCALE * (k*two_hi + hi))


def check(y):
    nmax = 2*y
    prime = bytearray([1]) * (nmax + 1)
    prime[0:2] = bytes(2)
    for p in range(2, isqrt(nmax) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((nmax-p*p)//p+1)
    weights = {}
    for p in range(2, nmax+1):
        if prime[p]:
            n = p
            while n <= nmax:
                if n % 12 == 1:
                    weights[n] = log_bounds(p)
                n *= p
    prefix_lo = prefix_hi = worst = reading_lo = reading_hi = 0
    for n in range(nmax+1):
        lo, hi = weights.get(n, (0, 0))
        prefix_lo += lo - SCALE//4
        prefix_hi += hi - SCALE//4
        worst = max(worst, abs(prefix_lo), abs(prefix_hi))
        if n <= y or not hi:
            continue
        def ramp(x):
            return max(Fraction(0), x / n - 1)
        w = 4*((ramp(Fraction(2*y)) - ramp(Fraction(7*y,4))) -
               (ramp(Fraction(5*y,4)) - ramp(Fraction(y))))
        assert 0 <= w <= Fraction(4, 5)
        reading_lo += floor(w*lo)
        reading_hi += ceil(w*hi)
    lo2, hi2 = log_bounds(2)
    lo5, hi5 = log_bounds(5)
    lo7, hi7 = log_bounds(7)
    # Four-cut of x(log x-1) is exactly Y log(2^32 / (7^7 5^5)).
    main_lo = floor(KAPPA*y*(32*lo2 - 7*hi7 - 5*hi5))
    main_hi = ceil(KAPPA*y*(32*hi2 - 7*lo7 - 5*lo5))
    error = [reading_lo-main_hi, reading_hi-main_lo]
    predicted = ceil(Fraction(8,5)*worst + 48*KAPPA*SCALE)
    admissible = floor(KAPPA*y*SCALE/8)
    assert max(map(abs, error)) <= predicted
    assert predicted <= admissible
    return {'Y': y,'residue': 1,'modulus': 12,'kappa': '1/4','fixedPointScale': SCALE,
            'prefixAbsUpperScaled': worst,'actualCombinedErrorScaled': error,
            'provedPrefixBudgetUpperScaled': predicted,'allowedCombinedErrorScaled': admissible,
            'primesInDyadicClass': sum(prime[n] and n%12 == 1 for n in range(y+1,nmax+1))}


if __name__ == '__main__':
    rows = [check(y) for y in (4096, 16384)]
    destination = Path(__file__).with_name('rational-riesz-checks.json')
    destination.write_text(json.dumps(rows,indent=2)+'\n',encoding='utf-8',newline='\n')
    for row in rows:
        print(json.dumps(row))
