"""Second check of the 16 n² product comparisons.

NumPy. Odd-only sieve, binary quadratic form enumeration, and a separate
integer log majorant. The final optional comparison reruns the polynomial
splitter from check_long_runs.py against the full table of represented primes.
"""
from math import isqrt
from decimal import Decimal

import numpy as np

END = 32000
LIMIT = END**2
UNIT = 10**12
MANTISSA = 2**16
CHUNK = 1 << 22


def odd_prime_bits(limit):
    # The bit with index j refers to 2*j + 1.
    base = []
    for q in range(3, isqrt(limit)+1, 2):
        if all(q % p for p in base if p*p <= q):
            base.append(q)
    stop = (limit+1)//2
    packed = np.zeros((stop+7)//8, dtype=np.uint8)
    count = 1  # prime 2
    for start in range(0, stop, CHUNK):
        end = min(stop, start+CHUNK)
        flags = np.ones(end-start, dtype=np.uint8)
        if not start:
            flags[0] = 0
        for q in base:
            if q*q >= 2*end:
                break
            first = max(q*q//2, start+((q//2-start) % q))
            flags[first-start::q] = 0
        count += int(np.count_nonzero(flags))
        packed[start//8:(end+7)//8] = np.packbits(flags, bitorder="little")
    return packed, count


def mark_norms(limit, prime):
    # 4p = a^2 + 23 b^2 with a and b positive and of like parity.
    # a=0 would be the ramified prime. p=2 has no representation.
    split = np.zeros_like(prime)
    total = 0
    for b in range(1, isqrt((4*limit-1)//23)+1):
        a = np.arange(1 if b % 2 else 2, isqrt(4*limit-23*b*b)+1, 2, dtype=np.int64)
        q = (a*a+23*b*b)//4
        j = q[q % 2 == 1]//2
        j = j[(prime[j//8] >> (j % 8).astype(np.uint8)) & 1 == 1]
        np.bitwise_or.at(split, j//8, (1 << (j % 8)).astype(np.uint8))
        total += len(j)
    return split, total


def log_table():
    # For D <= x <= 2D, sum t^j/j, t=(x-D)/x, with t<=1/2.
    # After 32 terms the tail is <= 2*t^33/33.
    d = MANTISSA
    x = np.arange(d, 2*d+1, dtype=np.int64)
    u = np.full_like(x, UNIT)
    acc = np.zeros_like(x)
    for j in range(1, 33):
        u = (u*(x-d)+x-1)//x
        acc += (u+j-1)//j
    u = (u*(x-d)+x-1)//x
    return acc+(2*u+32)//33


def certify(split, end):
    # One bound at each square, using the upper endpoint of the
    # mantissa bin. Aggregate in arbitrary-size integers.
    table = log_table()
    mass = weighted = count = 0
    k = 4
    margin = None

    def at_square(k, m, w, old):
        gap = 4*UNIT*k**3*(k-2)-48*(k*k*m-w)-UNIT*(2*k+1)**2
        assert gap > 0, (k, gap)
        return (gap, k) if old is None or gap*old[1]**3 < old[0]*k**3 else old

    for start in range(0, len(split), CHUNK//8):
        marks = np.unpackbits(split[start:start+CHUNK//8], bitorder="little")
        p = 2*(np.flatnonzero(marks).astype(np.int64)+8*start)+1
        powers = np.left_shift(1, np.arange(31, dtype=np.int64))
        e = np.searchsorted(powers, p, side="right")-1
        d = powers[e]
        m = (p*MANTISSA+d-1)//d
        upper = e*table[-1] + table[m-MANTISSA]
        for q, u in zip(map(int, p), map(int, upper)):
            while k*k < q:
                margin = at_square(k, mass, weighted, margin)
                k += 1
            mass += u
            weighted += q*u
            count += 1
    while k <= end:
        margin = at_square(k, mass, weighted, margin)
        k += 1
    gap, k = margin
    print("Second minimum normalized margin", Decimal(gap)/(48*UNIT*k**3), "at k =", k)
    return count


def compare(split, limit):
    from check_long_runs import prime_chunks, split_only
    # Verify membership on every polynomial hit, then use equality of
    # cardinalities. Both underlying lists contain distinct primes.
    count = 0
    for p in prime_chunks(limit):
        j = split_only(p)//2
        assert np.all((split[j//8] >> (j % 8).astype(np.uint8)) & 1 == 1)
        count += len(j)
    return count


def main():
    assert LIMIT < 2**30 and UNIT*MANTISSA+2*MANTISSA < 2**63
    assert 33*32*UNIT < 2**63
    bits, count = odd_prime_bits(LIMIT)
    print("Independent prime count", count, flush=True)
    split, hits = mark_norms(LIMIT, bits)
    print("Positive norm representations of primes", hits, flush=True)
    count_split = certify(split, END)
    assert hits == count_split
    print("Independent triangular check passed, distinct marks", count_split, flush=True)
    assert compare(split, LIMIT) == count_split
    print("Full polynomial and quadratic-form sets agree through", LIMIT)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
