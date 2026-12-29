# Adaptive four-site families

Written argument using [Oriented](../orb-phase2-29/Oriented.md) and [GraphRank](../orb-phase2-29/GraphRank.md). Take edges 02, 13 and 23 of width k ≥ 1, and chunk k. A terminal child has widths u on 01, k+u on 23 and v on 03 and 12, where u+v ≤ k.

## One child per split

In fact Δ = 0 whenever the last two physical widths are at most k, with arbitrary first two widths. Write a,b,c,d for the split entries, D for the parent deficiency, and S for their sum. Put M=max(a+b,c+d) and N=max(a+d,b+c).

Saturate u+v=k. Singleton and triple capacities stay fixed, and the 02 partition gains capacity. The other two partitions require exactly

    2v ≥ M−D,    2u ≥ N−D−k

for child deficiency at most D. Each right side is at most 2k by the parent cuts. Their sum is at most k. Indeed M+N is S plus one of a−c, c−a, b−d, d−b. For the first, S≤D, a≤D+k and −c≤k. For the second, S−a≤D+k by the triple cut and c≤k. The other two follow by symmetry. Thus M+N≤2D+2k.

If both demands are positive, rounding their halves up costs at most floor((k+2)/2)≤k in total. Otherwise one bin suffices. Distribute any leftover arbitrarily. The all-positive split gives equal deficiencies for all children, proving Δ=0.

## Two sharp families

* Physical widths (2k,2k,k,k). The split (2k,0,−k,−k) has D=k by routing k along 02 and using the singleton bound. Its 01 cut forces v≥k. The split (2k,−2k,−k,k) also has D=k by routing both diagonals. Its 03 cut forces 2u≥k. Hence no common child exists, including unsaturated children. For odd k, the split (0,0,−1,1) routes on 32. Every full orientation leaves four odd residuals summing to zero, so positive cost is at least two. Net one on each diagonal and one on 32 attain two. The parity upper bound gives O=2. For even k, O=0.
* Physical widths (k,k,k,k). Both (k,k,−k,−k) and (k,−k,−k,k) route exactly on the diagonals. They force v≥k and 2u≥k respectively, again excluding a common child. For odd k only sites 2 and 3 have mismatched parity. The first balanced split forces positive cost at least one, attained with diagonal net flows k and net one on 23. Thus O=1 for odd k and O=0 for even k.

The cut argument uses only integer capacities. It covers intermediate replacements that appear after scaling and does not infer a common graph for all linear maps. No numerical enumeration or Lean run was used.
