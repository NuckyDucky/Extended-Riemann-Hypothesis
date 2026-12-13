"""Small examples for docs/proofs/using-the-techniques.md. Python 3.11+, no packages.

Roots, labels, matrix inversion and products use integers. Logs, heights and
integrals are numerical illustrations. This program makes no interval claims.
"""
import argparse
from decimal import Decimal, localcontext
from functools import cache
from math import fsum, gcd, isclose, isqrt, log, pi, prod, sqrt

RESIDUES = (1, 5, 7, 11)
# Rows in order of residue, then identity / swap / turn.
Q = ((1, 1, 1, -1), (1, -1, 1, 1), (1, 1, -1, 1), (1, -1, -1, -1))
A = ((1, 1, -2), (1, -1, 0), (1, 1, 1))
M = tuple(tuple(x*y for x in q for y in a) for q in Q for a in A)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def height():
    # Converting these inputs to binary floats before log(1+r^2) loses digits.
    with localcontext() as ctx:
        ctx.prec = 55
        x = Decimal("4.749479070945369e-8")
        y = Decimal("0.509892982511772")
        pi = Decimal("3.141592653589793238462643383279502884197169399375105821")
        return 2*pi / (160*(1+(x/y)**2).ln())


def odd_sample():
    # First 100,000 odd integers in the cosine reference at s = 3/2.
    r = 1/pi
    n = 100_000
    corrected = 16*r**3 * fsum(1/(2*k+1)**3 for k in range(n))
    tail = 4*r**3/(2*n-1)**2
    print(f"Residue = {r:.10f}, C(3/2) partial = {corrected:.10f}, "
          f"tail bound ~ {tail:.3g}, recovered zeta(3) ~ {corrected/(14*r**3):.10f}")


def labels(limit):
    """Direct reduction of X^3-X-1. Meant for small, inspectable windows."""
    for p in range(5, limit+1, 2):
        if p == 23 or any(p % d == 0 for d in range(3, isqrt(p)+1, 2)):
            continue
        roots = sum((x*x*x-x-1) % p == 0 for x in range(p))
        yield p, 3*RESIDUES.index(p % 12) + {3: 0, 1: 1, 0: 2}[roots]


def mark(i):
    return A[i % 3][2]


def table(data, m):
    counts = [0]*12
    for p, i in data.items():
        if m//2 < p <= m:
            counts[i] += 1
    channels = [dot(counts, column) for column in zip(*M)]
    for i, row in enumerate(M):
        norm = (24, 8, 12)[i % 3]
        for j, other in enumerate(M):
            assert dot(row, other) == (norm if i == j else 0)
        assert dot(row, channels) == norm*counts[i]
    print(f"m = {m}, primes = {sum(counts)}, Gram and inverse checked")
    print("  class counts", [counts[i:i+3] for i in range(0, 12, 3)])
    print("  channels    ", [channels[i:i+3] for i in range(0, 12, 3)])
    turns = [p for p, i in data.items() if m//2 < p <= m and i == 2]
    split = [p for p, i in data.items() if m//2 < p <= m and i == 0]
    a, b = prod(turns), prod(split)
    assert gcd(a, b) == 1
    print("  turns", turns, "identities", split)
    print(f"  A = {a}, B = {b}, A - B^2 = {a-b*b}")
    print(f"  unweighted = {len(turns)-2*len(split)}, score = {8*(log(a)-2*log(b)):.9f}")


def power_example():
    # For a turn at 73 the residue is 1 and every third power is the identity.
    raw = [8 if k % 3 else -16 for k in range(1, 7)]
    sift = raw.copy()
    for k, v in enumerate(raw, 1):
        sift[k-1] = v - v*(k % 2 == 0) - v*(k % 3 == 0) + v*(k % 6 == 0)
    prime = sift.copy()
    # The only nontrivial divisor coprime to six for 1 <= k <= 6 is 5 at k=5.
    prime[4] -= sift[0]
    print("73 powers 1..6", raw, "sifted", sift, "inverted", prime)


def window(data, start, stop, distance, events):
    @cache
    def shell(m):
        return {p: 8*mark(i)*log(p) for p, i in data.items()
                if m//2 < p <= m and i in (0, 2)}

    def score(m):
        return fsum(shell(m).values())

    def sextic(m):
        return fsum(mark(i)*log(p) for p, i in data.items() if m//2 < p <= m)

    @cache
    def previous(k):
        a, b = 2*(k-1)**2, 2*k*k
        return fsum(score(n)/(n*(n+1)) for n in range(a, b))/(1/a-1/b)

    def block(m):
        return previous(isqrt(m//2))

    def distant(m):
        w = shell(m)
        # Both orders. Equality with the requested distance is excluded.
        far = fsum(w[p]*w[q] for p in w for q in w if abs(p-q) > distance)
        near = fsum(w[p]*w[q] for p in w for q in w if abs(p-q) <= distance)
        assert isclose(near+far, score(m)**2, rel_tol=1e-10, abs_tol=1e-7)
        return far

    def positive_area(f):
        return fsum(2*(1/sqrt(m)-1/sqrt(m+1))*max(0, f(m)) for m in range(start, stop))

    print(f"cells [{start}, {stop}), H = {distance}")
    print(f"  epsilon = {log(distance)/log(start):.9f}, delta = {log(stop)/log(start)-1:.9f}")
    for m in range(start, stop):
        if events and (m == start or sextic(m) != sextic(m-1) or block(m) != block(m-1)):
            print(f"  plot {m}  sextic {sextic(m):.9f}  degree-24 {score(m):.9f}  "
                  f"block {block(m):.9f}")
        if m == start or shell(m) != shell(m-1) or block(m) != block(m-1):
            print(f"  m = {m}, score = {score(m):.9f}, previous = {block(m):.9f}, "
                  f"distant = {distant(m):.9f}")
    area, mean_area = positive_area(score), positive_area(block)
    signed = fsum(distant(m)/(m*(m+1)) for m in range(start, stop))
    print(f"  positive area = {area:.9f}, block area = {mean_area:.9f}, "
          f"signed distant integral = {signed:.9f}")
    print("  finite comparisons", area <= distance, mean_area <= distance, signed < 3*distance/4)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shell", type=int, default=853, help="integer cutoff for the class table")
    parser.add_argument("--start", type=int, default=829, help="first cell")
    parser.add_argument("--stop", type=int, default=877, help="first omitted cell")
    parser.add_argument("--distance", type=int, default=24, help="strict separation threshold")
    parser.add_argument("--events", action="store_true", help="also print both curves at each change")
    args = parser.parse_args()
    if args.shell < 46 or not 72 <= args.start < args.stop < args.start**2:
        parser.error("use shell >= 46 and 72 <= start < stop < start^2")
    if args.distance <= 1 or args.distance**2 >= args.start:
        parser.error("use 1 < distance < sqrt(start)")
    print(f"Marked height = {height():.6f}")
    odd_sample()
    data = dict(labels(max(73, args.shell, args.stop-1)))
    assert data[73] == 2
    power_example()
    table(data, args.shell)
    window(data, args.start, args.stop, args.distance, args.events)


if __name__ == "__main__":
    main()
