"""Assemble the vertex-algebra identity (voa_crossing_identity.py) into finite integer crossing arrays.

  [i=j][a=b] = sum_{R1} f1(i,a,r) g1(j,b,r) + sum_{R2} f2(j,a,r) g2(i,b,r)      (a, b: Fock states of weight <= E)
Layout 1 (cut {i,a}|{j,b}), bridge r = (m, eta1, eta2, k):
  f1 = sum_{i': h(i')=eta1} Binv(i,i') C(N,m)(-1)^(N-m) <a|u_{i'}(A+m)|k>,  g1 = [h(j)=eta2] <k|v_j(-1-A+N-m)|b>
Layout 2 (cut {j,a}|{i,b}):
  f2 = [h(j)=eta2] <a|v_j(-1-A+N-m)|k>,  g2 = -eps sum_{i'} Binv(i,i') C(N,m)(-1)^(N-m) <k|u_{i'}(A+m)|b>
with N = eta1 + eta2 - 1 and Binv = C^{-1} (integral: C is unimodular)."""
import sys, itertools
import numpy as np
E2, W2, K, NMODES = (int(x) for x in sys.argv[1:5])
SHIFTS = [int(x) for x in sys.argv[5].split(",")]
K2 = int(sys.argv[6]) if len(sys.argv) > 6 else 0   # number of psi* in each creator-side label
sys.argv = ["voa", "0", str(E2), str(W2), str(K), str(NMODES)]
_K2 = K2
src = open("voa_crossing_identity.py", encoding="utf-8").read()
exec(src.split("# labels: creator side")[0])
odd = [2 * i + 1 for i in range(NMODES)]
K2 = _K2
U = [(P, Q) for P in itertools.combinations(odd, K) for Q in itertools.combinations(odd, K2)]
V = [(Q, P) for (P, Q) in U]                      # conjugate labels: psi <-> psi*
h2 = [sum(P) + sum(Q) for P, Q in U]               # doubled weights (same list for V)
vac = bidx[0]
def state(P, Q):
    v = np.zeros(D, dtype=np.int64); v[vac] = 1
    for kind, r2 in reversed(field_list(P, Q)): v = mode(kind, -r2) @ v
    return v
L = len(U)
C = np.zeros((L, L), dtype=np.int64)
for a_, (P, Q) in enumerate(U):
    for b_, (P2, Q2) in enumerate(V):
        N = (h2[a_] + h2[b_]) // 2 - 1
        C[a_, b_] = (umode(field_list(P, Q), N) @ state(P2, Q2))[vac]
detC = round(np.linalg.det(C.astype(float)))
Binv = np.round(np.linalg.inv(C.astype(float))).astype(np.int64)
assert abs(detC) == 1 and np.array_equal(Binv @ C, np.eye(L, dtype=np.int64)), "pairing not unimodular"
Y = [i for i, m in enumerate(basis) if wt2(m) <= E2]
eps = (-1) ** ((K + K2) * (K + K2))
etas = sorted(set(h2))
print(f"K={K}+{K2}, {NMODES} modes: |X| = {L}, |Y| = {len(Y)} (weight <= {E2/2}), naive bridge |X||Y| = {L*len(Y)}, det C = {detC}")
for A in SHIFTS:
    T = np.zeros((L, len(Y), L, len(Y)), dtype=np.int64)
    R1 = set(); R2 = set()
    for e1 in etas:
        for e2 in etas:
            N = (e1 + e2) // 2 - 1
            for m in range(N + 1):
                cm = int(np.prod([1])) * __import__("math").comb(N, m) * (-1) ** (N - m)
                # left factors over i (combine i' of weight e1 with Binv)
                Ui = [sum(Binv[i, ip] * umode(field_list(*U[ip]), A + m) for ip in range(L) if h2[ip] == e1)
                      for i in range(L)]
                Vj = [umode(field_list(*V[j]), -1 - A + N - m) if h2[j] == e2 else None for j in range(L)]
                for i in range(L):
                    if isinstance(Ui[i], int): continue
                    Ui_d = Ui[i].toarray()
                    for j in range(L):
                        if Vj[j] is None: continue
                        Vj_d = Vj[j].toarray()
                        # layout 1: <a|Ui|k><k|Vj|b>, layout 2: -eps <a|Vj|k><k|Ui|b>
                        M1 = cm * (Ui_d[np.ix_(Y, range(D))] @ Vj_d[np.ix_(range(D), Y)])
                        M2 = -eps * cm * (Vj_d[np.ix_(Y, range(D))] @ Ui_d[np.ix_(range(D), Y)])
                        T[i, :, j, :] += M1 + M2
                        R1 |= {(m, e1, e2, k) for k in range(D) if Ui_d[Y, k].any() and Vj_d[k, Y].any()}
                        R2 |= {(m, e1, e2, k) for k in range(D) if Vj_d[Y, k].any() and Ui_d[k, Y].any()}
    target = np.einsum("ij,ab->iajb", np.eye(L, dtype=np.int64), np.eye(len(Y), dtype=np.int64))
    print(f"  shift A={A:+d}: exact = {np.array_equal(T, target)}, |R1| = {len(R1)}, |R2| = {len(R2)}, max |Binv| = {int(np.abs(Binv).max())}, max bridge weight: R1 {max(wt2(basis[r[3]]) for r in R1)/2}, R2 {max(wt2(basis[r[3]]) for r in R2)/2}")
