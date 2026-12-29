# Current grouping check

Run `python -I -B CurrentCheck29.py` from this directory. The standard-library check passed in 2.088 seconds using exact integers. It reads no Lean artifacts. The convention follows [RankMethod.md](../orb-phase2-29/RankMethod.md#L63).

| Widths | Ordered pairs | Boundary bins | Interior bins | Size 1 | Size 2 | Size 4 |
|---|---:|---:|---:|---:|---:|---:|
| 0 through 128 | 723,905 | 8,385 | 176,800 | 65 | 8,320 | 176,800 |

The final three columns count bins by multiplicity across both regions. The two occurrences of 176,800 count different sets.

For every ordered pair in [0,w]² put L=2a−w, K=2b−w, A=a−b and B=a+b−w. The signed clockwise currents (A,B,−A,−B) have outgoing minus incoming values (L,K,−L,−K). A negative current reverses its edge. Zero has dimension one and a single sign choice. With u=|A| and v=|B|, the sum u+v=max(|L|,|K|) has the parity of w. The checker also compares t=(w−u−v)/2 against the distance to the nearest boundary min(a,b,w−a,w−b).

The forward pass indexes by (U,t,A≥0,B≥0), where U=u+t. The independent inverse pass enumerates every U from 0 through w, V=w−U and t from 0 through min(U,V), then all distinct signed choices for u=U−t and v=V−t. The formulas a=(w+A+B)/2 and b=(w−A+B)/2 have even numerators since A+B and B−A have parity u+v. Both numerators lie in [0,2w] since |A|+|B|≤w. Each inverse deletes its matching key. No keys or bins remained.

Each bin has multiplicity μ=(1 if u=0 else 2)(1 if v=0 else 2). The t=0 boundary has 4w ordered pairs for w>0 and one for w=0. The interior has max(w−1,0)² pairs. For each U the distinct interior widths consume exactly 2^U−2^(U−min(U,V)) states on the first axis and likewise for V. Including t=0 would add the entire 2^U and 2^V again.

## Cost profiles

Matching all coefficients μ tests equality for arbitrary signed profiles on these finite grids by linearity. Direct and weighted sums were also compared separately on each region for u−3v, (−1)^u·2^v, −1, 0, 1, 2^u+2^v, 1+u²+7v, and the indicator of (1,1). For nonnegative costs R, the sum over distinct bins is at most the direct sum, which is at most four times the distinct sum. For R≥1 the upper slack is at least the sum of 4−μ over those bins. Constant −1 violates the upper bound on every boundary.

The indicator of (1,1) gives direct cost 4 and distinct cost 1 at w=2 on the boundary (U,t)=(1,0), and at w=4 in the interior (2,1). Thus four is sharp even for interior grouping. If R≥1 is required everywhere, take 1 plus M times the same indicator and let M grow to approach four. For the interior at w=4 the other bins contribute positive slack.

This is finite arithmetic evidence. It does not verify Lean elaboration, tensor packing or rank estimates.
