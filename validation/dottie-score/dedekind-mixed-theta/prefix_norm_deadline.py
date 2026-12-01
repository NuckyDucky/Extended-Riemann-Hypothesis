"""Search for distinct green-prime witnesses using only cubic data through m."""
from itertools import combinations
from math import factorial, gcd, isqrt
from sys import argv


def witnesses(m, excluded_through):
    cycles, greens = [], []
    for p in range(2, m + 1):
        if p == 23 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        roots = sum((x**3 - x - 1) % p == 0 for x in range(p))
        if roots == 0:
            cycles.append(p)
        if roots == 3:
            greens.append(p)
    needed = (len(cycles) + 1) // 2 - len(greens)
    if needed <= 0:
        return needed, []
    guard = factorial(excluded_through)
    norms = []
    for y in sorted({p - q for p in cycles for q in cycles}):
        a, b = y**3 - 70*y - 1, 3*y*y - 24
        n = a*a + 23*b*b
        mask = guard * abs(b)
        while (common := gcd(n, mask)) > 1:
            n //= common
        norms.append((y, n))
    hits = sorted((d, y, z) for (y, n), (z, v) in combinations(norms, 2)
                  if (d := gcd(n, v)) > 1)
    used, found = 1, []
    for d, y, z in hits:
        if gcd(d, used) == 1:
            used *= d
            found.append((d, y, z))
            if len(found) == needed:
                break
    return needed, found


if __name__ == "__main__":
    cutoff = int(argv[1]) if len(argv) > 1 else 151
    if cutoff < 23:
        raise SystemExit("Use a cutoff at least 23 to exclude the ramified prime.")
    excluded_through = int(argv[2]) if len(argv) > 2 else cutoff
    if excluded_through < cutoff:
        raise SystemExit("Exclude all primes through the cutoff.")
    needed, hits = witnesses(cutoff, excluded_through)
    print("Green arrivals required:", max(0, needed))
    print("Witnesses (cofactor, first difference, second difference):", hits)
    if needed > 0:
        print("Green-side deadline:", hits[-1][0] if len(hits) == needed else "uncertified")
