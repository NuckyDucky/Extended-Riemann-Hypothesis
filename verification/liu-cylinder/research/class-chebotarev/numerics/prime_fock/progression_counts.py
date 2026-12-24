"""Distinct-part state counts for residue-class mode sets {n = a mod q}, cumulative to energy B.
Checks ingredient (b): bits(E+H) / sqrt(bits(E)^2 + bits(H)^2) -> 1 (quadrature), as for Neveu-Schwarz (1 mod 2)."""
import math
B = 40000
def cum_bits(modes):
    c = [0.0] * (B + 1); c[0] = 1.0
    for m in modes:
        for e in range(B, m - 1, -1):
            c[e] += c[e - m]
    out, s = [], 0.0
    for e in range(B + 1):
        s += c[e]; out.append(math.log2(s))
    return out
for (a, q) in [(1, 2), (1, 4), (3, 4), (1, 3), (2, 3)]:
    bits = cum_bits([n for n in range(1, B + 1) if n % q == a % q])
    rows = []
    for E, H in [(5000, 5000), (10000, 10000), (20000, 20000), (10000, 30000)]:
        rows.append(bits[E + H] / math.hypot(bits[E], bits[H]))
    print(f"modes {a} mod {q}: quadrature ratios " + ", ".join(f"{r:.4f}" for r in rows))
