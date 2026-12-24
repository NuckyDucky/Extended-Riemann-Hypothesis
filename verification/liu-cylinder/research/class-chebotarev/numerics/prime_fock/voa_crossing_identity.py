"""Many-mode two-ordering identity for the charged NS free fermion (the d = 1 Hecke point of the
cylinder's theta family), built from the vertex-algebra commutator formula -- our own code.

Modes psi_t, psi*_t (t in Z + 1/2), {psi_t, psi*_s} = delta_{t+s,0}.  Fock slots: (0, r) for psi_{-r},
(1, r) for psi*_{-r}, r > 0; psi_r (r > 0) annihilates slot (1, r), psi*_r annihilates slot (0, r).
Label u = psi_{-r1}..psi_{-rk} psi*_{-s1}..psi*_{-sl}|0>, field Y(u,z) = :d^(r1-1/2)psi ... d^(sl-1/2)psi*:,
d^(j)psi(z) = sum_t binom(-t-1/2, j) psi_t z^(-t-1/2-j).  Y(u,z) = sum_n u_(n) z^(-n-1).

Identity tested, for labels u, v of weight h (charge 0, so even), N = 2h-1, A + B = -1:
  sum_m C(N,m)(-1)^(N-m) [u_(A+m) v_(B+N-m) - v_(B+N-m) u_(A+m)] = c(u,v) Id,
with c(u,v) = vacuum coefficient of u_(N) v.  Checked on states of weight <= E inside a larger truncation."""
import itertools, sys
from fractions import Fraction
from math import comb, factorial
import numpy as np
import scipy.sparse as spm

H2 = int(sys.argv[1]) if len(sys.argv) > 1 else 4      # doubled label weight (h = H2/2)
E2 = int(sys.argv[2]) if len(sys.argv) > 2 else 4      # doubled weight of test states
W2 = int(sys.argv[3]) if len(sys.argv) > 3 else 22     # doubled truncation weight
RMAX2 = W2                                            # largest doubled mode used

slots = [(k, r2) for r2 in range(1, RMAX2 + 1, 2) for k in (0, 1)]   # r2 = 2r odd
sidx = {s: i for i, s in enumerate(slots)}
def wt2(mask): return sum(slots[i][1] for i in range(len(slots)) if mask >> i & 1)
# basis: all masks of doubled weight <= W2 (enumerate by DFS)
basis = []
def dfs(i, mask, w):
    if i == len(slots): basis.append(mask); return
    dfs(i + 1, mask, w)
    if w + slots[i][1] <= W2: dfs(i + 1, mask | (1 << i), w + slots[i][1])
dfs(0, 0, 0)
bidx = {m: i for i, m in enumerate(basis)}
D = len(basis)
def op_slot(i, create):
    rows, cols, vals = [], [], []
    for c, m in enumerate(basis):
        occ = m >> i & 1
        if create == bool(occ): continue
        sign = (-1) ** bin(m & ((1 << i) - 1)).count("1")
        n = m ^ (1 << i)
        if n in bidx: rows.append(bidx[n]); cols.append(c); vals.append(sign)
    return spm.csr_matrix((vals, (rows, cols)), shape=(D, D), dtype=np.int64)
cache = {}
def mode(kind, t2):
    """kind 0 = psi, 1 = psi*; t2 = 2t (odd)."""
    key = (kind, t2)
    if key in cache: return cache[key]
    if abs(t2) > RMAX2: M = spm.csr_matrix((D, D), dtype=np.int64)
    elif t2 < 0: M = op_slot(sidx[(kind, -t2)], True)                  # creation psi_{-r} / psi*_{-r}
    else: M = op_slot(sidx[(1 - kind, t2)], False)                      # annihilation
    cache[key] = M; return M
def gbinom(x, k):
    num = 1
    for i in range(k): num *= (x - i)
    return num // factorial(k)   # exact: binomial of an integer

def field_list(P, Q):
    return [(0, r2) for r2 in P] + [(1, s2) for s2 in Q]

ucache = {}
def umode(fields, n):
    """u_(n): coefficient of z^(-n-1) in :prod d^(j)phi(z):, normal ordered (creators left)."""
    target = -n - 1
    key = (tuple(fields), n)
    if key in ucache: return ucache[key]
    tot = spm.csr_matrix((D, D), dtype=np.int64)
    js = [(r2 - 1) // 2 for _, r2 in fields]
    rng = [t for t in range(-RMAX2, RMAX2 + 1) if t % 2 != 0]
    def rec(i, acc_exp, choice):
        if i == len(fields):
            if acc_exp != target: return
            coeff = 1
            for (kind, _), j, t2 in zip(fields, js, choice):
                coeff *= gbinom(-(t2 + 1) // 2, j)
            if coeff == 0: return
            # normal order: stable sort creators (t2<0) before annihilators, sign of permutation
            order = sorted(range(len(choice)), key=lambda a: (choice[a] > 0, a))
            perm_sign = 1
            seen = list(order)
            for a in range(len(seen)):
                for b in range(a + 1, len(seen)):
                    if seen[a] > seen[b]: perm_sign = -perm_sign
            M = spm.identity(D, dtype=np.int64, format='csr')
            for a in order: M = M @ mode(fields[a][0], choice[a])
            nonlocal_tot[0] = nonlocal_tot[0] + (coeff * perm_sign) * M
            return
        j = js[i]
        for t2 in rng:
            e = -(t2 + 1) // 2 - j
            rest_max = sum(RMAX2 for _ in range(len(fields) - i - 1))
            rec(i + 1, acc_exp + e, choice + [t2])
    nonlocal_tot = [tot]
    rec(0, 0, [])
    ucache[key] = nonlocal_tot[0]
    return nonlocal_tot[0]

# labels: creator side u = psi-only K-subsets of the first NMODES modes (all weights), annihilator side v = psi*-only
K = int(sys.argv[4]) if len(sys.argv) > 4 else 2
NMODES = int(sys.argv[5]) if len(sys.argv) > 5 else 3
odd = [2 * i + 1 for i in range(NMODES)]
sideU = [(P, ()) for P in itertools.combinations(odd, K)]
sideV = [((), Q) for Q in itertools.combinations(odd, K)]
labels = sideU
print(f"K = {K}, first {NMODES} modes, |labels| = {len(sideU)}, Fock dim = {D}")
vac = bidx[0]
def state(P, Q):
    v = np.zeros(D, dtype=np.int64); v[vac] = 1
    for kind, r2 in reversed(field_list(P, Q)): v = mode(kind, -r2) @ v
    return v
small = [i for i, m in enumerate(basis) if wt2(m) <= E2]
C = np.zeros((len(sideU), len(sideV)), dtype=np.int64)
ok = True
for a, (P, Q) in enumerate(sideU):
    fu = field_list(P, Q)
    for b, (P2, Q2) in enumerate(sideV):
        fv = field_list(P2, Q2)
        N = (sum(P) + sum(Q2)) // 2 - 1          # h_u + h_v - 1
        uNv = umode(fu, N) @ state(P2, Q2)
        C[a, b] = uNv[vac]
        for A in (-1, 0):
            Bc = -1 - A
            lhs = spm.csr_matrix((D, D), dtype=np.int64)
            for m in range(N + 1):
                cm = comb(N, m) * (-1) ** (N - m)
                U = umode(fu, A + m); V = umode(fv, Bc + N - m)
                lhs = lhs + cm * (U @ V - (-1) ** (K * K) * V @ U)
            sub = lhs.toarray()[np.ix_(small, small)]
            target = C[a, b] * np.eye(len(small), dtype=np.int64)
            if not np.array_equal(sub, target):
                ok = False
                print(f"  MISMATCH u={sideU[a]} v={sideV[b]} A={A}")
print("identity holds on all test states for all label pairs and shifts:", ok)
Cm = np.array(C, dtype=float)
print("pairing c(u,v) =", C.tolist(), " det =", round(np.linalg.det(Cm), 6))
