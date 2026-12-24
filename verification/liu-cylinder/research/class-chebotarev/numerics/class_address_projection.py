"""Comparison only (NOT a Lean input): assume Liu's Cor. 91.3, an admissible F on R^2 with Euclidean pair distances.
Pulling F back along a linear map A: (class-address space) -> R^2 gives an admissible F with distances |A(v_g - v_h)|.
Search for the 2D projection of the four S4 class addresses (centralizers 3,4,24,4 in gap labeling) with the
largest normalized gap g/h, where h = the larger planar pairing (Liu normalizes the unit square to h = 2 and gap 2(sqrt2-1))."""
import numpy as np
rng = np.random.default_rng(1)
c = np.array([3.0, 4.0, 24.0, 4.0])
V = np.diag(np.sqrt(c))                      # four orthogonal class addresses with |v_g|^2 = c_g (an isometric copy)
def ngap(P):
    d = lambda i, j: np.linalg.norm(P[i]-P[j])
    pair = max(d(0,1)+d(2,3), d(0,3)+d(1,2))
    return (d(0,2)+d(1,3)-pair)/pair
best = (-1, None)
for _ in range(200000):
    A = rng.normal(size=(4, 2)); A, _ = np.linalg.qr(A)   # orthonormal 2-frame
    g = ngap(V @ A)
    if g > best[0]: best = (g, A)
print(f"exact 3-dim class-address metric: normalized gap {ngap(V):.4f}")
print(f"best orthogonal 2D projection:   normalized gap {best[0]:.4f}  (unit square: {(2*np.sqrt(2)-2)/2:.4f})")
# star-metric closure: averaging star metrics gives a star metric, gap 0 (checked on random mixtures)
th = rng.random((1000, 4)); w = rng.random(1000); w /= w.sum(); tb = w @ th
D = tb[:, None] + tb[None, :]
print("averaged star metric gap:", round(D[0,2]+D[1,3]-max(D[0,1]+D[2,3], D[0,3]+D[1,2]), 12))
