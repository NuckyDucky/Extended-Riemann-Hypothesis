#!/usr/bin/env python3
"""Exact checks for the all-order Dottie fold parity proof.

The reduced Dottie fold is the unique formal solution of

    (1 + z + T) T' = (exp(2*a*z) - 1)/a,   T=z^2+O(z^3).

Writing T=sum(tau_n*z^n/n!) removes every division from the coefficient
recurrence.  This script checks three logically separate pieces:

1. the exact integer-polynomial EGF recurrence through a requested order;
2. the universal 2-adic lower bound ell_n and its normalized F_2[a]
   residue recurrence;
3. the finite-support residue table that supplies the one extra factor of
   two at every Frobenius-critical even index.

The all-order proof appears in Section 5 of main.tex.
The computations below check its finite identities.
"""

from __future__ import annotations

import argparse
from math import comb


ZPoly = list[int]


def trim(poly: ZPoly) -> ZPoly:
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def zero() -> ZPoly:
    return [0]


def monomial(power: int, coefficient: int) -> ZPoly:
    out = [0] * (power + 1)
    out[power] = coefficient
    return out


def add(left: ZPoly, right: ZPoly) -> ZPoly:
    out = [0] * max(len(left), len(right))
    for index in range(len(out)):
        out[index] = (
            (left[index] if index < len(left) else 0)
            + (right[index] if index < len(right) else 0)
        )
    return trim(out)


def scale(scalar: int, poly: ZPoly) -> ZPoly:
    return trim([scalar * value for value in poly])


def mul(left: ZPoly, right: ZPoly) -> ZPoly:
    out = [0] * (len(left) + len(right) - 1)
    for i, left_value in enumerate(left):
        if left_value == 0:
            continue
        for j, right_value in enumerate(right):
            if right_value:
                out[i + j] += left_value * right_value
    return trim(out)


def integer_v2(value: int) -> int:
    if value == 0:
        return 10**9
    value = abs(value)
    return (value & -value).bit_length() - 1


def poly_v2(poly: ZPoly) -> int:
    return min(integer_v2(value) for value in poly)


def binomial_v2(n: int, k: int) -> int:
    # Legendre/Kummer in binary-digit form.
    return k.bit_count() + (n - k).bit_count() - n.bit_count()


def ell(n: int) -> int:
    """Universal EGF lower-bound exponent."""
    if n < 2:
        raise ValueError("ell is only used for n>=2")
    if n % 2 == 0:
        return n // 2
    m = (n - 1) // 2
    return m + 1 + integer_v2(m)


def exact_tau(order: int, show_progress: bool) -> list[ZPoly]:
    """Compute tau_n in Z[a] from the division-free EGF recurrence."""
    tau = [zero() for _ in range(order + 1)]
    for n in range(1, order):
        value = monomial(n - 1, 2**n)
        if n >= 2:
            value = add(value, scale(-n, tau[n]))
        for k in range(2, n):
            product = mul(tau[k], tau[n - k + 1])
            value = add(value, scale(-comb(n, k), product))
        tau[n + 1] = value
        if show_progress and (n % 8 == 0 or n == order - 1):
            print(f"  exact EGF recurrence: {n}/{order - 1}", flush=True)
    return tau


def residue_mask(poly: ZPoly, exponent: int) -> int:
    divisor = 2**exponent
    mask = 0
    for power, value in enumerate(poly):
        assert value % divisor == 0
        if (value // divisor) & 1:
            mask ^= 1 << power
    return mask


def f2_mul(left: int, right: int) -> int:
    out = 0
    while right:
        if right & 1:
            out ^= left
        left <<= 1
        right >>= 1
    return out


def residue_recurrence(order: int) -> list[int]:
    """Compute normalized residues solely in F_2[a]."""
    residue = [0] * (order + 1)
    for m in range(1, order // 2 + 1):
        even_index = 2 * m
        if even_index > order:
            break

        even = 1 if m == 1 else 0
        if m % 2 == 0:
            even ^= residue[2 * m - 1]
        for r in range(1, m):
            if ((m - 1) & r) == r:  # Lucas: C(m-1,r) is odd.
                even ^= f2_mul(residue[2 * r], residue[2 * (m - r)])
        residue[even_index] = even

        odd_index = even_index + 1
        if odd_index > order:
            break
        odd = even
        if m == 1:
            odd ^= 1 << 1
        if m == 2:
            odd ^= 1 << 3
        for r in range(1, m):
            if ((m - 1) & r) == r:
                odd ^= f2_mul(residue[2 * r], residue[2 * (m - r) + 1])
        residue[odd_index] = odd
    return residue


def format_f2(mask: int) -> str:
    if mask == 0:
        return "0"
    terms = []
    for power in range(mask.bit_length()):
        if not ((mask >> power) & 1):
            continue
        terms.append("1" if power == 0 else ("a" if power == 1 else f"a^{power}"))
    return "+".join(terms)


def verify_termwise_inequalities(order: int, show_progress: bool) -> None:
    """Stress-check the three inequalities proved casewise in the note."""
    for n in range(2, order + 1):
        assert n >= ell(n + 1)
        assert integer_v2(n) + ell(n) >= ell(n + 1)
        for k in range(2, n):
            assert (
                binomial_v2(n, k) + ell(k) + ell(n - k + 1)
                >= ell(n + 1)
            ), (n, k)
        if show_progress and (n % 256 == 0 or n == order):
            print(f"  valuation inequalities: {n}/{order}", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--exact-order", type=int, default=40)
    parser.add_argument("--inequality-order", type=int, default=2048)
    parser.add_argument("--residue-order", type=int, default=256)
    args = parser.parse_args()
    if min(args.exact_order, args.inequality_order, args.residue_order) < 9:
        parser.error("all requested orders must be at least 9")

    print("[1/4] Building exact integer-polynomial EGF coefficients ...", flush=True)
    tau = exact_tau(args.exact_order, show_progress=True)
    assert tau[2] == [2]
    assert tau[3] == [-4, 4]
    assert tau[4] == [0, -12, 8]
    for n in range(2, args.exact_order + 1):
        assert poly_v2(tau[n]) >= ell(n), (n, poly_v2(tau[n]), ell(n))

    print("[2/4] Checking the all-order valuation inequalities ...", flush=True)
    verify_termwise_inequalities(args.inequality_order, show_progress=True)

    print("[3/4] Solving the normalized binary residue recurrence ...", flush=True)
    residues = residue_recurrence(args.residue_order)
    expected = {
        2: 1,
        3: 0b11,       # 1+a
        4: 0b10,       # a
        5: 0b1001,     # 1+a^3
        6: 0b10,       # a
        7: 0b100,      # a^2
        9: 0b10000,    # a^4
    }
    actual_nonzero = {
        n: residues[n] for n in range(2, args.residue_order + 1) if residues[n]
    }
    assert actual_nonzero == expected, actual_nonzero

    for n in range(2, args.exact_order + 1):
        assert residue_mask(tau[n], ell(n)) == residues[n], n

    # The only baseline failures relative to the desired ramified congruence
    # occur at even n=2m with m a power of two.  The residue table supplies
    # the extra factor for every such m>=4.
    for m in range(3, args.exact_order // 2 + 1):
        target = m + 2 - m.bit_count()
        for n in (2 * m, 2 * m + 1):
            if n <= args.exact_order:
                assert poly_v2(tau[n]) >= target, (n, target, poly_v2(tau[n]))

    print("[4/4] Reporting the finite-support certificate ...", flush=True)
    for n in sorted(expected):
        print(f"  r_{n} = {format_f2(expected[n])}")
    print(
        "ALL-ORDER DOTTIE EGF CHECK: PASS\n"
        "  division-free recurrence: exact\n"
        "  universal ell_n bound: casewise theorem, stress-tested\n"
        "  normalized residue support: finite and exact\n"
        "  Frobenius-critical even residues: zero from n=8 onward",
        flush=True,
    )


if __name__ == "__main__":
    main()
