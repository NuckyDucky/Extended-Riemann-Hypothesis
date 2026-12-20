"""Integer check of the triangular inequality up to 32,000^2.

Requires NumPy. Reuses the small exact certificate for independent spot
checks. No files, prime database, zero tables or floating-point decisions.
"""
from decimal import Decimal
from math import isqrt, prod

import numpy as np

from split_certificate import B as SMALL_SCALE, completely_split, ln, primes

END = 32000
LIMIT = END**2
STEP = 1 << 20
SCALE = 1 << 33
TERMS = 16
SQUARE = np.zeros(23, dtype=bool)
SQUARE[[j*j % 23 for j in range(1, 23)]] = True


def prime_chunks(limit):
    base = primes(isqrt(limit))
    for first in range(0, limit+1, STEP):
        stop = min(first + STEP, limit+1)
        sieve = np.ones(stop-first, dtype=bool)
        if not first:
            sieve[:2] = False
        for p in base:
            if p*p >= stop:
                break
            j = max(p*p, ((first+p-1)//p)*p)
            sieve[j-first::p] = False
        yield first + np.flatnonzero(sieve).astype(np.int64)


def split_only(p):
    # (-23/p)=(p/23) at odd unramified primes. The square screen
    # includes 2 and excludes 23. Test X^p = X in the cubic quotient.
    p = p[SQUARE[p % 23]]
    if not p.size:
        return p
    a, b, c = np.ones_like(p), np.zeros_like(p), np.zeros_like(p)
    for shift in range(int(p[-1]).bit_length()-1, -1, -1):
        u, v = 2*b*c, c*c
        a, b, c = (a*a+u) % p, (2*a*b+u+v) % p, (b*b+2*a*c+v) % p
        odd = ((p >> shift) & 1) != 0
        a, b, c = np.where(odd, c, a), np.where(odd, (a+c) % p, b), np.where(odd, b, c)
    return p[(a == 0) & (b == 1) & (c == 0)]


def log_bound(z, q):
    """Upper bound for SCALE*log(z/q), with 1 <= z/q <= 2."""
    a, b = z-q, z+q
    assert np.all(a >= 0) and np.all(3*a <= b)

    def multiply(u):
        return (u*a + b-1)//b

    u = multiply(SCALE)
    total = 0
    for j in range(TERMS):
        total = total + (2*u + 2*j)//(2*j+1)
        u = multiply(multiply(u))
    # The omitted terms are at most 2 u/(2 TERMS+1) times 9/8.
    den = 4*(2*TERMS+1)
    return total + (9*u + den-1)//den


LOG2 = log_bound(2, 1)
POWERS = 1 << np.arange(31, dtype=np.int64)


def log_upper(p):
    k = np.searchsorted(POWERS, p, side="right") - 1
    return k * LOG2 + log_bound(p, POWERS[k])


def direct_checks():
    # Small instances evaluated as the two literal natural numbers.
    for n in range(1, 7):
        x = 16*n*n
        marked = [p for p in primes(x) if completely_split(p)]
        z = prod(pow(p, x-p) for p in marked)
        assert z**3 * n**(64*n**5) < (n+1)**(64*n**5)
    # Scalar and vector tests on both sides of powers of two.
    edge = np.array(sorted({x for k in range(31) for x in (2**k-1, 2**k, 2**k+1)
                            if 0 < x <= LIMIT}), dtype=np.int64)
    for p, u in zip(edge, log_upper(edge)):
        assert int(u)*SMALL_SCALE >= ln(int(p))[1]*SCALE


def marked_primes(limit, stats):
    for p in prime_chunks(limit):
        stats[0] += len(p)
        marked = split_only(p)
        if stats[0] == len(p):
            assert list(map(int, p)) == primes(min(limit, STEP-1))
            assert list(map(int, marked)) == [int(x) for x in p if completely_split(int(x))]
        upper = log_upper(marked)
        if marked.size:
            for j in (0, len(marked)//2, -1):
                x = int(marked[j])
                assert completely_split(x) and int(upper[j])*SMALL_SCALE >= ln(x)[1]*SCALE
        # Leave the fixed-width vector type before any product p*log_bound(p).
        yield from zip(map(int, marked), map(int, upper))


def check(end):
    # Cubic squaring and ceil division operate in signed 64-bit integers.
    assert 4 <= end <= END and LIMIT < 2**30
    assert 5*LIMIT**2 < 2**63
    assert SCALE*(2**29)+2*LIMIT < 2**63
    assert 2*TERMS*(2*SCALE+2*TERMS)+9*SCALE+30*LOG2 < 2**63
    stats = [0]
    stream = marked_primes(end**2, stats)
    sentinel = (end**2+1, 0)
    p, u = next(stream, sentinel)
    count = mass = weighted = 0
    margin = None
    for k in range(4, end+1):
        x = k*k
        while p <= x:
            count += 1
            mass += u
            weighted += p*u
            p, u = next(stream, sentinel)
        gap = 4*SCALE*k**3*(k-2) - 48*(x*mass-weighted) - SCALE*(2*k+1)**2
        assert gap > 0, (k, gap)
        if margin is None or gap*margin[1]**3 < margin[0]*k**3:
            margin = gap, k
        if k % 8000 == 0:
            print(f"Checked through X={x:,}, {count:,} split primes", flush=True)
    assert (p, u) == sentinel
    gap, k = margin
    print("Rational primes", stats[0], "split primes", count)
    print("Minimum normalized lower margin after chord allowance",
          Decimal(gap) / (48*SCALE*k**3), "at k =", k)
    print(f"PASS through {end**2:,}, covering {end//4:,} product comparisons.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    direct_checks()
    check(END)
