# Full orientations and attainable cut losses

Run python -I -B OrientedSmall29.py. This is an exact finite check of [Oriented (1)](../orb-phase2-29/Oriented.md) and the definition of Δ in [GraphRank](../orb-phase2-29/GraphRank.md). It does not test the arbitrary matrix-map upper estimate.

For every labeled simple graph on four cyclic vertices and every physical width vector in {0,1,2}⁴, enumerate every permitted split. Cache by graph and split because P is determined by the split parity. This gives 64·625 = 40,000 distinct tests. An extra 86 tests use the two diagonals each of width k, physical widths (k,0,k,0), for k=2,3,4,5. The maximum losses there are 0,1,0,1.

For each split independently minimize positive residual cost over signed edge flows −g,−g+2,…,g. These enumerate all possible divergences, ignoring permutations of parallel bits. Check twice the minimum against all 81 nested-cut numerators, and separately check the path-predecessor sets of one minimizing orientation attain it. All 40,086 tests passed. On four vertices only 02 and 13 cross, so the terminal family is explicit. For the simple cases k=1 it includes deleting both crossing bits and each of the two paired replacements. Each physical split minimizes over outcomes before taking the maximum over splits.

Let O be max over splits of the full-orientation optimum minus d_G at the same split. Let F be floor(|P|/2). Among the 16 crossing simple graphs and 81 physical-width vectors each, the counts are

| Δ | O | F | Cases |
|---|---|---|---|
|0|0|0|402|
|0|0|1|16|
|0|1|1|720|
|0|2|2|75|
|1|1|1|76|
|1|2|2|7|

Thus Δ < O in 802 of 1,296 crossing cases. All three distinctions occur with positive physical widths.

* On 02,13,23 of unit width, b=(2,2,1,1) gives (Δ,O,F)=(0,2,2). At l=(0,0,−1,1), edge 23 alone can meet demand. Full orientation creates unit mismatches at 0 and 1, and parity forces residuals odd at 2 and 3 too. Their total is zero, so positive cost is at least two. Every split has some terminal alternative with no rank loss.
* With just unit diagonals and b=(1,1,2,2), the triple is (0,0,1). The nested estimate saves the full parity allowance.
* The same diagonals with b=(1,2,1,2) give (1,1,1), while b=(2,2,2,2) gives (1,2,2). Thus full orientation can overcharge even when some loss really occurs.

No Lean replay, graph-rank theorem verification or universal sharpness claim.
