"""Can the S4 class-address four-point metric (d^2 = c_i + c_j, c = 4,3,4,24 for the gap labeling) be placed
isometrically in the plane? A Euclidean 4-point metric is planar iff its Cayley-Menger determinant vanishes
(zero 3-volume). Also checks Euclidean embeddability (Gram matrix PSD) for completeness."""
import numpy as np
c = np.array([3.0, 4.0, 24.0, 4.0])        # x0 = a = 3, x1 = b = 4, x2 = d = 24, x3 = c = 4
D2 = c[:, None] + c[None, :]; np.fill_diagonal(D2, 0)
CM = np.ones((5, 5)); CM[0, 0] = 0; CM[1:, 1:] = D2
vol2 = np.linalg.det(CM) / 288.0          # squared volume of the 3-simplex (Cayley-Menger, n = 3)
G = -0.5 * (D2 - D2[0][None, :] - D2[:, 0][:, None])[1:, 1:]   # Gram matrix based at x0
print("Gram eigenvalues (all >= 0 => Euclidean):", np.round(np.linalg.eigvalsh(G), 4))
print(f"squared 3-volume = {vol2:.4f}  (0 iff planar; > 0 => needs 3 dimensions)")
d = np.sqrt(D2)
gap = d[0, 2] + d[1, 3] - max(d[0, 1] + d[2, 3], d[0, 3] + d[1, 2])
print(f"gap = {gap:.4f}; normalized by the larger pairing: {gap / max(d[0,1]+d[2,3], d[0,3]+d[1,2]):.4f}  (Liu's planar value: sqrt2 - 1 = 0.4142 with his normalization h = 2)")
