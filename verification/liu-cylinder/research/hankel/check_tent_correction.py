"""Exact, coefficient-by-coefficient checks for the past and full-turn tents.

Only the standard library is used. Run with assertions enabled. Prime weights
log(p) and the centering constant beta/6 stay symbolic throughout.
"""
from fractions import Fraction as F
from math import isqrt


def primes(bound):
    for p in range(24, bound + 1):
        if all(p % d for d in range(2, isqrt(p) + 1)):
            yield p


def split(p):
    return sum((x**3 - x - 1) % p == 0 for x in range(p)) == 3


def principal(p):
    return any((a := isqrt(4*p - 23*b*b))**2 + 23*b*b == 4*p
               and (a - b) % 2 == 0 for b in range(isqrt(4*p // 23) + 1))


def tent(r, z):
    return max(0, min(z - r, 1 - r*z))


def cap(r, z):
    return max(0, z - r) - max(0, z - 1)


def check_past(ps):
    r = F(15, 16)
    assert [p for p in ps if r*p < 64] == [59]
    assert [tent(r, F(64, 59)*r**j) for j in range(3)] == [0, F(11, 236), F(15, 944)]
    assert F(11, 236) + F(15, 944) == cap(r, F(64, 59)) == F(1, 16)
    assert 64*r**16 <= 23 < 64*r**15
    count = 0
    for X in map(F, (23, 59, 64, 128, 1024, 4096)):
        n = 1
        while X*r**(n-1) > 23:
            n += 1
        # After multiplication by sqrt(X), the centering has constant
        # coefficient -X times beta/6, including the last (negative) term.
        assert -sum(X*r**j*(1-r) for j in range(n)) - X*r**n == -X
        for p in ps:
            z = X/p
            c = cap(r, z)
            for j in range(n):
                c -= tent(r, z*r**j)
                assert c == cap(r, z*r**(j+1))
                count += 1
            assert c == 0
    return count


def add(row, i, c):
    """Accumulate c*r^i in the basis 1,...,r^6 for r^7=1/2."""
    a, b = divmod(i, 7)
    row[b] += c * F(2)**(-a)


def wide(z, h):
    # Multiply the claimed identity by sqrt(X). If k=i-j the translated
    # prime coefficient is r^i*T_r(z*r^(-k)). Count equal shifts together.
    R = F(2)**(-h//7)
    terms = [F(0)]*7
    zz = z**7
    for k in range(1-h, h):
        y7 = zz*F(2)**k
        if y7 <= F(1, 2) or y7 >= 2:
            continue
        for i in range(max(k, 0), min(h, h+k)):
            if y7 <= 1:
                add(terms, i-k, z)
                add(terms, i+1, -1)
            else:
                add(terms, i, 1)
                add(terms, i-k+1, -z)
    assert terms == [tent(R, z)] + [0]*6, (z, h, terms)
    # An independent calculation using the original triangle in TurnStack.
    if h == 21:
        f1, f8, f64 = (max(0, y-1) for y in (R*z, z, z/R))
        assert -56*(F(9, 8)*f8 - f1 - f64/8) == 56*terms[0]


def check_wide(ps):
    count = 0
    for h in (7, 21):
        R = F(2)**(-h//7)
        center = [F(0)]*7
        shifts = set()
        for i in range(h):
            for j in range(h):
                shifts.add(i-j)
                add(center, j, 1)
                add(center, j+1, -1)
        assert len(shifts) == 2*h - 1
        assert center == [h*(1-R)] + [0]*6
        # Hinge points and a range including all split contributions.
        for X in (F(59, 8), 59, 64, 118, 472, 512):
            assert X / R <= 4096
            for p in ps:
                wide(F(X, p), h)
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the identities.")
    ps = [p for p in primes(4096) if split(p)]
    assert ps == [p for p in primes(4096) if principal(p)]
    print(f"{len(ps)} split primes in (23, 4096], cubic and principal form agree")
    print(f"{check_past(ps)} exact partial telescopes including the endpoint")
    print(f"{check_wide(ps)} exact width comparisons for h=7,21")
    print("59 at X=64 gives 0, 11/236, 15/944 and cap 1/16")
    print("13 and 41 translates, signed triangle coefficient +56")
