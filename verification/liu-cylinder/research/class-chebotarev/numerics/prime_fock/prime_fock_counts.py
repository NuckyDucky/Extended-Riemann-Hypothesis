"""Prime Fock space: do squarefree "states" graded by prime-sum energy give quadrature savings?

A study-side check, not formalization. States are finite sets of distinct modes, and the
energy of a state is the sum of its mode energies. Two mode systems are compared:
  - primes:  modes are the primes p, energy p (squarefree n with energy = sum of prime factors);
  - NS:      modes k = 0, 1, 2, ..., doubled energy 2k+1 (the Neveu-Schwarz grading).
For each, bits(B) = log2 #{states with energy <= B}.

Quadrature test. Pick energies E and H; set a = bits(E), b = bits(H), c = bits(E + H).
Compare c with sqrt(a^2 + b^2) (the Euclidean law) and with a + b (no saving).

Usage: python prime_fock_counts.py [Bmax]
"""
import math
import sys

BMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20000


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    return [i for i in range(n + 1) if sieve[i]]


def distinct_part_counts(parts, bmax):
    """ways[s] = number of sets of distinct parts with sum exactly s (s <= bmax)."""
    ways = [0] * (bmax + 1)
    ways[0] = 1
    for p in parts:
        if p > bmax:
            break
        for s in range(bmax, p - 1, -1):
            if ways[s - p]:
                ways[s] += ways[s - p]
    return ways


def cumulative_bits(ways):
    out, acc = [], 0
    for w in ways:
        acc += w
        out.append(math.log2(acc))
    return out


def report(name, bits, energies):
    print(f"\n== {name}")
    print(f"{'B':>7} {'bits(B)':>9} {'bits/sqrt(B)':>12} {'bits/sqrt(B/lnB)':>16}")
    for B in energies:
        print(f"{B:>7} {bits[B]:>9.2f} {bits[B] / math.sqrt(B):>12.4f} "
              f"{bits[B] / math.sqrt(B / math.log(B)):>16.4f}")


def quadrature(name, bits, pairs):
    print(f"\n-- quadrature test ({name}): c = bits(E+H) vs sqrt(a^2+b^2) and a+b")
    print(f"{'E':>6} {'H':>6} {'a':>7} {'b':>7} {'c':>7} {'sqrt':>7} {'a+b':>7} {'c/sqrt':>7} {'c/(a+b)':>8}")
    for E, H in pairs:
        a, b, c = bits[E], bits[H], bits[E + H]
        q = math.hypot(a, b)
        print(f"{E:>6} {H:>6} {a:>7.2f} {b:>7.2f} {c:>7.2f} {q:>7.2f} {a + b:>7.2f} "
              f"{c / q:>7.3f} {c / (a + b):>8.3f}")


if __name__ == "__main__":
    P = primes_upto(BMAX)
    prime_bits = cumulative_bits(distinct_part_counts(P, BMAX))
    # NS modes with doubled energy 2k+1; compare at doubled energy B
    ns_parts = list(range(1, BMAX + 1, 2))
    ns_bits = cumulative_bits(distinct_part_counts(ns_parts, BMAX))
    pts = [B for B in (100, 300, 1000, 3000, 10000, BMAX) if B <= BMAX]
    report("primes (energy = sum of prime factors)", prime_bits, pts)
    report("NS fermions (doubled energy, parts 1,3,5,...)", ns_bits, pts)
    half = BMAX // 2
    pairs = [(half // 4, half // 4), (half // 2, half // 2), (half, half),
             (half // 8, half), (half // 3, 2 * half // 3)]
    quadrature("primes", prime_bits, pairs)
    quadrature("NS", ns_bits, pairs)
