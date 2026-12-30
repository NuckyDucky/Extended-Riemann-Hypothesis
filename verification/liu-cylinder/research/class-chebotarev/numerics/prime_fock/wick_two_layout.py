"""Naive many-mode extension of the two-ordering readout (Wick only, no energy grading).

Fock space on M modes (Jordan-Wigner). Labels i = r-subsets of modes; Psi_i = psi_{i_1} ... psi_{i_r},
Psi_i^dag its adjoint. Claim: for all labels i, j,
   [i=j] * Id  =  Psi_i Psi_j^dag  -  sum_{S subset of i cap j, S != i} c_{i,j,S} Psi_{j minus S}^dag Psi_{i minus S}
with integer c (+-1) that factor as s(S,i) s(S,j) s(|S|).  If so this is an exact two-layout integer
decomposition of the crossing [i=j][a=b]: layout 1 = Psi_i Psi_j^dag (cut {i,a}|{j,b}),
layout 2 = the S-sum (cut {j,a}|{i,b}, intermediate index (S, k))."""
import itertools, numpy as np
import sys
M, r = int(sys.argv[1]), int(sys.argv[2])
dim = 1 << M
def psi(m):
    A = np.zeros((dim, dim), dtype=np.int64)
    for s in range(dim):
        if s >> m & 1:
            sign = (-1) ** bin(s & ((1 << m) - 1)).count("1")
            A[s ^ (1 << m), s] = sign
    return A
P = [psi(m) for m in range(M)]
def Psi(sub):
    A = np.eye(dim, dtype=np.int64)
    for m in sub: A = A @ P[m]
    return A
labels = list(itertools.combinations(range(M), r))
I = np.eye(dim, dtype=np.int64)
coef_ok, factor_table = True, {}
for i in labels:
    for j in labels:
        T = (I if i == j else 0 * I) - Psi(i) @ Psi(j).T
        common = sorted(set(i) & set(j))
        terms, keys = [], []
        for k in range(0, len(common) + 1):
            for S in itertools.combinations(common, k):
                if len(S) == r: continue
                iS = tuple(m for m in i if m not in S); jS = tuple(m for m in j if m not in S)
                terms.append((Psi(jS).T @ Psi(iS)).ravel()); keys.append(S)
        A = np.stack(terms, axis=1).astype(float)
        c, *_ = np.linalg.lstsq(A, T.ravel().astype(float), rcond=None)
        resid = np.abs(A @ c - T.ravel()).max()
        ci = np.round(c).astype(int)
        if resid > 1e-9 or not np.all(np.abs(ci) == 1): coef_ok = False
        for S, v in zip(keys, ci): factor_table[(i, j, S)] = v
print(f"M={M}, r={r}: exact with coefficients in {{+1,-1}} for all {len(labels)**2} label pairs: {coef_ok}")
def pos_sign(S, lab): return (-1) ** sum(lab.index(m) for m in S)
by_size = {}
for (i, j, S), v in factor_table.items():
    by_size.setdefault(len(S), set()).add(v * pos_sign(S, i) * pos_sign(S, j))
print("c * s(S,i) * s(S,j) depends only on |S|:", {k: sorted(v) for k, v in by_size.items()})
