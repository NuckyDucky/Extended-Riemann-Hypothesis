"""Exact finite cells for the compositum of the discriminant -23 splitting field and Q(zeta_12)."""
from fractions import Fraction
from math import isqrt, prod
import json

CUTOFF = 877


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def splitting():
    records = {}
    for p in range(5, CUTOFF + 1):
        if not prime(p) or p % 12 != 1:
            continue
        roots = [x for x in range(p) if (x**3 - x - 1) % p == 0]
        sign = pow(-23, (p - 1) // 2, p)
        # A separable cubic has identity, transposition or 3-cycle as Frobenius.
        assert p != 23 and (sign == 1) == (len(roots) in (0, 3))
        if sign == 1:
            records[p] = roots
    return records


def sextic_character_products(m):
    """Four exact exponential sums for the signed sextic trace on this cell."""
    products = [Fraction(1) for _ in range(4)]
    for p in range(m//2 + 1, m + 1):
        if p <= 3 or p == 23 or not prime(p):
            continue
        root_count = sum((x**3 - x - 1) % p == 0 for x in range(p))
        signed = 1 - root_count
        chi3 = 1 if p % 3 == 1 else -1
        chi4 = 1 if p % 4 == 1 else -1
        for i, value in enumerate((1, chi3, chi4, chi3 * chi4)):
            products[i] *= Fraction(p)**(signed * value)
    return products


def compute():
    records = splitting()
    first_negative = None
    sample = []
    for m in range(6, CUTOFF + 1):
        lower = [p for p in records if m//2 < p <= m]
        upper = [p for p in lower if len(records[p]) == 3]
        lower_only = [p for p in lower if p not in upper]
        r, s = prod(lower_only), prod(upper)
        sign = (r > s*s) - (r < s*s)
        if sign < 0 and first_negative is None:
            first_negative = m
        if m in (828, 829, 852, 853, 877):
            from_suffixes = Fraction(1)
            for k in range(1, m):
                count = sum(p > k for p in lower) - 3 * sum(p > k for p in upper)
                from_suffixes *= Fraction(k + 1, k)**count
            assert from_suffixes == Fraction(r, s*s)
            twists = sextic_character_products(m)
            assert prod(twists) == Fraction(r, s*s)**4
            sample.append({"m": m, "lowerOnlyPrimes": lower_only, "upperSplitPrimes": upper,
                           "r": r, "s": s, "sSquared": s*s, "sign": sign,
                           "sexticProductsByCharacter": [str(value) for value in twists]})
    return {"testedThrough": CUTOFF, "discriminant": -23, "firstUpperSplitPrime": min(p for p,v in records.items() if v),
            "firstNegativeCellEndpointFrom6": first_negative, "cells": sample,
            "supportAndCubicRoots": {str(p): roots for p,roots in records.items()}}


if __name__ == "__main__":
    print(json.dumps(compute(), indent=2))
