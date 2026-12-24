"""Lattice vertex operators e^alpha(z) are mutually (super)local iff the lattice form is integral.
Test which quadratic forms on O_K are integral for sample fields:
  Minkowski form  Q(x) = sum_v |sigma_v(x)|^2  (what RayTheta uses, up to the t-scaling),
  trace form      Tr(x^2) (positive definite only for totally real K).
Gram matrices on an integral basis; integrality = all Gram entries in Z."""
import numpy as np
from fractions import Fraction
def gram(emb_basis, form):
    n = len(emb_basis)
    G = np.zeros((n, n))
    for a in range(n):
        for b in range(n):
            G[a, b] = form(emb_basis[a], emb_basis[b])
    return G
def report(name, G):
    integral = np.allclose(G, np.round(G), atol=1e-9)
    print(f"{name:42s} Gram={np.round(G, 6).tolist()}  integral={integral}  det={np.linalg.det(G):.4f}")
# Q(sqrt 2): basis 1, sqrt2; two real embeddings
r2 = np.sqrt(2.0)
emb = [np.array([1.0, 1.0]), np.array([r2, -r2])]
mink = lambda x, y: float(np.sum(x * y))          # real places: sigma(x) sigma(y)
report("Q(sqrt2)  Minkowski = trace form", gram(emb, mink))
# Q(sqrt 5): basis 1, (1+sqrt5)/2
r5 = np.sqrt(5.0); ph = (1 + r5) / 2; phb = (1 - r5) / 2
report("Q(sqrt5)  Minkowski = trace form", gram([np.array([1.0, 1.0]), np.array([ph, phb])], mink))
# Q(i): one complex place; Minkowski |sigma(x)|^2 counted with weight 2 (= Tr(x xbar))
emb_c = [np.array([1 + 0j]), np.array([1j])]
herm = lambda x, y: float(2 * np.real(np.sum(x * np.conj(y))))
report("Q(i)      Minkowski 2Re(x ybar) = Tr(x ybar)", gram(emb_c, herm))
# Q(cbrt 2): one real + one complex place, basis 1, a, a^2 ; not CM, not totally real
a = 2 ** (1 / 3); w = np.exp(2j * np.pi / 3)
def em(k): return (np.array([a ** k]), np.array([(a * w) ** k]))
basis = [em(k) for k in range(3)]
mixed = lambda x, y: float(np.real(x[0][0] * y[0][0]) + 2 * np.real(x[1][0] * np.conj(y[1][0])))
G = np.array([[mixed(basis[i], basis[j]) for j in range(3)] for i in range(3)])
report("Q(cbrt2)  Minkowski (real + complex place)", G)
