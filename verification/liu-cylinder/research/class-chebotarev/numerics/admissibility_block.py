"""Block length needed for a strict-gap valuation to force S_L = T_{02,13}(2^L) not<=_a T_L = T_{01,23}(+)T_{03,12}.
From the axioms alone: F(S_L) = L (d02 + d13) log 2 (A3 + Lemma 32.A); F(T_L) <= L max(pairings) log 2 + F(D_V(2))
(A2 for the summands, A6 for the tagged sum); F(D_V(2)) <= (minimum spanning tree length) log 2 (chain of
pair diagonals contracted at shared legs, the Lemma 32.A triangle argument). So F(S_L) > F(T_L) once
L > MST / gap, and then S_L not<=_a T_L by (A4)."""
import numpy as np, itertools
def report(name, d):
    gap = d[0][2]+d[1][3]-max(d[0][1]+d[2][3], d[0][3]+d[1][2])
    edges = sorted((d[i][j], i, j) for i in range(4) for j in range(i+1, 4)); parent = list(range(4)); mst = 0
    def find(x):
        while parent[x] != x: x = parent[x]
        return x
    for w, i, j in edges:
        if find(i) != find(j): parent[find(i)] = find(j); mst += w
    print(f"{name:28s} gap {gap:.4f}  MST {mst:.4f}  block length L > MST/gap = {mst/gap:.1f}")
sq = [[0,1,np.sqrt(2),1],[1,0,1,np.sqrt(2)],[np.sqrt(2),1,0,1],[1,np.sqrt(2),1,0]]
report("unit square (Liu's plane)", sq)
c = [3.0, 4.0, 24.0, 4.0]
report("S4 class addresses (exact)", [[0 if i == j else np.sqrt(c[i]+c[j]) for j in range(4)] for i in range(4)])
