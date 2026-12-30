"""Unimodular points in the cylinder's theta family (Hecke: the class of the different is a square).
For an ideal a with a^2 * different = (mu), mu totally positive, the form Tr(x y / mu) on a is
integral, unimodular and positive definite -- one member of RayTheta's family of place-weighted
Minkowski forms (weights e^{h_v} proportional to 1/sigma_v(mu))."""
import numpy as np
def real_quadratic(name, basis_pairs, mu_pair):
    # basis_pairs: list of (sigma1(x), sigma2(x)); mu_pair: (sigma1(mu), sigma2(mu)), both > 0
    w = np.array([1 / mu_pair[0], 1 / mu_pair[1]])
    G = np.array([[np.sum(w * np.array(x) * np.array(y)) for y in basis_pairs] for x in basis_pairs])
    print(f"{name:34s} mu=({mu_pair[0]:.4f},{mu_pair[1]:.4f})  Gram={np.round(G, 9).tolist()}  det={np.linalg.det(G):.6f}")
r5 = 5 ** 0.5; ph, phb = (1 + r5) / 2, (1 - r5) / 2
# Q(sqrt5): different (sqrt5); a = O_K; mu = phi*sqrt5 = (5+sqrt5)/2, totally positive
real_quadratic("Q(sqrt5), a = O_K, mu = (5+sqrt5)/2", [(1, 1), (ph, phb)], ((5 + r5) / 2, (5 - r5) / 2))
r2 = 2 ** 0.5
# Q(sqrt2): different (2 sqrt2) = (sqrt2)^3; a = (sqrt2)^-1 O_K? need a^2 d = (mu): a = (1/sqrt2)O_K gives (sqrt2); mu = (1+sqrt2)sqrt2 = 2+sqrt2
a_basis = [(1 / r2, -1 / r2), (1.0, 1.0)]          # (1/sqrt2) * {1, sqrt2}
real_quadratic("Q(sqrt2), a = (1/sqrt2)O_K, mu = 2+sqrt2", a_basis, (2 + r2, 2 - r2))
# Q(i): different (2) = (1+i)^2; a = (1+i)^-1 Z[i]; form Tr(x ybar) = 2 Re(x ybar)
b = [(1 - 1j) / 2, 1j * (1 - 1j) / 2]
G = np.array([[2 * np.real(x * np.conj(y)) for y in b] for x in b])
print(f"{'Q(i), a = (1+i)^-1 Z[i], Tr(x ybar)':34s} Gram={np.round(G, 9).tolist()}  det={np.linalg.det(G):.6f}")
