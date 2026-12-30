"""State counts of lattice vertex algebras V_L for number-field lattices (character theta_L / eta^d).
Doubled weight of e^alpha (x) Heisenberg state = (alpha,alpha) + 2N.  Cumulative count to doubled weight B.
Quadrature test: bits(E+H) / sqrt(bits(E)^2 + bits(H)^2) -> 1 ?"""
import math, itertools, numpy as np
B = 6000
def theta_counts(G):
    d = len(G); G = np.array(G, dtype=float)
    lam = np.linalg.eigvalsh(G).min()
    R = int(math.sqrt(B / lam)) + 2
    th = [0] * (B + 1)
    for v in itertools.product(range(-R, R + 1), repeat=d):
        n = int(round(np.array(v) @ G @ np.array(v)))
        if n <= B: th[n] += 1
    return th
def boson(d):
    # prod_{n>=1} (1 - x^{2n})^{-d} up to x^B (doubled weight)
    p = [0.0] * (B + 1); p[0] = 1.0
    for _ in range(d):
        for n in range(1, B // 2 + 1):
            s = 2 * n
            for i in range(s, B + 1):
                p[i] += p[i - s]
    return p
def bits_cum(G):
    th = theta_counts(G); bo = boson(len(G))
    c = [0.0] * (B + 1)
    nz = [k for k in range(B + 1) if th[k]]
    for k in nz:
        for i in range(k, B + 1):
            c[i] += th[k] * bo[i - k]
    out, s = [], 0.0
    for e in range(B + 1):
        s += c[e]; out.append(math.log2(s))
    return out
cases = {"Z (K=Q, fermion)": [[1]], "Q(sqrt2) trace": [[2, 0], [0, 4]],
         "Q(sqrt5) trace": [[2, 1], [1, 3]], "Q(i) Tr(x ybar)": [[2, 0], [0, 2]]}
for name, G in cases.items():
    b = bits_cum(G)
    rs = [b[E + H] / math.hypot(b[E], b[H]) for E, H in [(1000, 1000), (2000, 2000), (3000, 3000), (1500, 4500)]]
    print(f"{name:20s} d={len(G)} bits(B)={b[B]:.1f}  quadrature ratios " + ", ".join(f"{r:.4f}" for r in rs))
