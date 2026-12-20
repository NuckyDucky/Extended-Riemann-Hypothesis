"""Exact finite checks for RotationMean.md. The test ordinates are synthetic."""
from fractions import Fraction as Q
from math import comb
from itertools import product


def square_norm(R, primes, a):
    """Squared angular norm divided by pi, using a single backward scan."""
    if not primes or len(primes) != len(a) or not 0 < primes[0]:
        raise ValueError("supply positive ordered frequencies and the same number of signed weights")
    b = Q(a[-1])
    total = Q(0)
    for j in range(len(primes) - 1, 0, -1):
        if primes[j - 1] >= primes[j]:
            raise ValueError("frequencies must be strictly increasing")
        r = Q(primes[j - 1], primes[j]) ** (2 * R)
        total += (1 - r * r) * b * b
        b = a[j - 1] + r * b
    return total + b * b


def pair_energy(R, d, zeros):
    """One quarter of the double sum in (7), avoiding angles and square roots."""
    return sum(Q((R*R + a*b) ** (2*d), ((R*R + a*a) * (R*R + b*b)) ** (d+1))
               for a in zeros for b in zeros) / 4


def coordinate_energy(R, d, zeros):
    """Squared length of the vector in Rotation (9) with a finite zero list."""
    total = Q(0)
    for k in range(2*d+1):
        coordinate = sum(Q(R ** (2*d-k) * g ** k, (R*R + g*g) ** (d+1)) for g in zeros)
        total += comb(2*d, k) * coordinate ** 2
    return total / 4


def main():
    if not __debug__:
        raise SystemExit("run without -O to keep assertions enabled")
    p = [2, 3, 5, 11, 23]
    counts = [0, 0, 0]
    for R in (2, 3, 5):
        gram = [[Q(min(x, y), max(x, y)) ** (2*R) for x in p] for y in p]
        for a in product((-1, 0, 2), repeat=len(p)):
            direct = sum(a[i]*a[j]*gram[i][j] for i in range(len(p)) for j in range(len(p)))
            assert square_norm(R, p, a) == direct
            assert (direct > 0) == any(a)
            counts[0] += 1
    for R in (2, 3):
        for zeros in ([0, 0], [-7, -2, -2, 2, 2, 7], [-11, -11, -3, 0, 0, 3, 11, 11]):
            values = pair_energy(R, R**4, zeros)
            diagonal = sum(Q(zeros.count(g)**2, (R*R+g*g)**2) for g in set(zeros)) / 4
            assert values == coordinate_energy(R, R**4, zeros)
            assert values >= diagonal
            counts[1] += 1
    for a, b, c in product(range(8), repeat=3):
        mult = a+b+2*c
        assert mult**2 >= a+b+4*c == mult+2*(a+c)-2*a
        counts[2] += 1
    assert Q(6+2*3-2, 16) == Q(5, 8)
    print(f"Exact comparisons: {counts[0]} angular scans, {counts[1]} finite vector norms,"
          f" {counts[2]} multiplicity triples.")


if __name__ == "__main__":
    main()
