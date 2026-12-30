"""Super Zeta readout D(Q) = jQk - kQj in the one-mode fermion picture.

Quaternions as 2x2 complex matrices: i -> i*sz, j -> i*sy, k -> i*sx (so ij = k, jk = i, ki = j).
One fermion mode: psi = sigma^- , psi^dag = sigma^+, N = psi^dag psi = (1+sz)/2.
Claims tested:
 (1) conjugation by exp(i theta N) is the turn about the quaternion axis i (fixes i, rotates j,k);
 (2) D(Q) is a charge-conserving two-ordering expression: D(Q) = c1 psi Q psi^dag + c2 psi^dag Q psi
     with no psi Q psi or psi^dag Q psi^dag part;
 (3) D is invariant under simultaneous turns about i (Q -> U Q U^-1 with U = exp(theta i / 2))."""
import numpy as np
sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.diag([1, -1]).astype(complex)
I2 = np.eye(2); qi, qj, qk = 1j * sz, 1j * sy, 1j * sx
assert np.allclose(qi @ qj, qk) and np.allclose(qj @ qk, qi) and np.allclose(qk @ qi, qj)
psi = np.array([[0, 0], [1, 0]], complex); psid = psi.conj().T
N = psid @ psi
assert np.allclose(psi @ psid + psid @ psi, I2)          # CAR = the quaternion relation in disguise
def expm(A):
    w, V = np.linalg.eig(A); return V @ np.diag(np.exp(w)) @ np.linalg.inv(V)
th = 0.7
U = expm(1j * th * N)
rot = lambda X: U @ X @ np.linalg.inv(U)
print("(1) e^{i th N} fixes i:", np.allclose(rot(qi), qi),
      "| rotates (j,k) by th:", np.allclose(rot(qj), np.cos(th) * qj - np.sin(th) * qk) or np.allclose(rot(qj), np.cos(th) * qj + np.sin(th) * qk))
D = lambda Q: qj @ Q @ qk - qk @ Q @ qj
rng = np.random.default_rng(0)
basis = lambda Q: [psi @ Q @ psid, psid @ Q @ psi, psi @ Q @ psi, psid @ Q @ psid]
rows, rhs = [], []
for _ in range(6):
    Q = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
    B = basis(Q)
    rows.append(np.stack([b.ravel() for b in B], axis=1)); rhs.append(D(Q).ravel())
A = np.concatenate(rows); y = np.concatenate(rhs)
c, res, *_ = np.linalg.lstsq(A, y, rcond=None)
print("(2) D(Q) = c1 psi Q psi^dag + c2 psi^dag Q psi + c3 psi Q psi + c4 psi^dag Q psi^dag with c =", np.round(c, 10),
      "| residual", float(np.linalg.norm(A @ c - y)))
Q = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
print("(3) D(rot Q) == rot D(Q):", np.allclose(D(rot(Q)), rot(D(Q))))
