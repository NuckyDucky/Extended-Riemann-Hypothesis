"""Choice-free four-point gap of the cylinder's class addresses (character-table columns; Gram identity).
For each group: the points are the class columns v_g = (chi(g))_chi, with Euclidean distance. We check
d(g,h)^2 = |C(g)| + |C(h)| (column orthogonality) and take the largest strict gap over all 4-subsets
and labelings. Predicted: a strict gap exists iff some four classes have centralizer orders
a < b <= c < d (sorted)."""
import numpy as np, itertools, math
w = np.exp(2j*np.pi/3)
tables = {  # rows: irreducible characters; columns: classes; cent: centralizer orders
 'C4':  (np.array([[1,1,1,1],[1,1j,-1,-1j],[1,-1,1,-1],[1,-1j,-1,1j]]), [4,4,4,4]),
 'S3':  (np.array([[1,1,1],[1,-1,1],[2,0,-1]]), [6,2,3]),
 'Q8':  (np.array([[1,1,1,1,1],[1,1,1,-1,-1],[1,1,-1,1,-1],[1,1,-1,-1,1],[2,-2,0,0,0]]), [8,8,4,4,4]),
 'D4':  (np.array([[1,1,1,1,1],[1,1,1,-1,-1],[1,1,-1,1,-1],[1,1,-1,-1,1],[2,-2,0,0,0]]), [8,8,4,4,4]),
 'A4':  (np.array([[1,1,1,1],[1,1,w,w*w],[1,1,w*w,w],[3,-1,0,0]]), [12,4,3,3]),
 'S4':  (np.array([[1,1,1,1,1],[1,-1,1,1,-1],[2,0,2,-1,0],[3,1,-1,0,-1],[3,-1,-1,0,1]]), [24,4,8,3,4]),
}
def gap(d, o):  # o = labeling (x0,x1,x2,x3)
    D = lambda i, j: d[o[i]][o[j]]
    return D(0,2)+D(1,3) - max(D(0,1)+D(2,3), D(0,3)+D(1,2))
for name, (T, cent) in tables.items():
    k = T.shape[1]
    d = [[np.linalg.norm(T[:, i]-T[:, j]) for j in range(k)] for i in range(k)]
    ok = all(abs(d[i][j]**2 - (cent[i]+cent[j])) < 1e-9 for i in range(k) for j in range(k) if i != j)
    best = max((gap(d, o), o) for S in itertools.combinations(range(k), 4) for o in itertools.permutations(S)) if k >= 4 else (None, None)
    pred = any((s := sorted(cent[i] for i in S))[0] < s[1] and s[2] < s[3] for S in itertools.combinations(range(k), 4)) if k >= 4 else False
    print(f"{name:3s} centralizers {cent}: d^2 = |C(g)|+|C(h)| {ok}; best gap {best[0] if best[0] is None else round(best[0], 4)}"
          f"{'' if best[1] is None else ' at classes ' + str(best[1])}; predicted strict gap: {pred}")
