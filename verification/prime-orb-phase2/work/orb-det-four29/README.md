# Width four with six legal signed columns

The ordered tests at lengths 3 and 13 cost at most the following amounts, indexed by the padded vertical width v. Reflection reverses the row.

| Length | v = 0 | 1 | 2 | 3 | 4 | Necessary sum if separation fails |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 1 | 4 | 16 | 24 | 6 | 48 |
| 13 | 1 | 4 | 16 | 64 | 91 | 208 |

The four inequalities and a total count of six force the histogram (1,2,0,2,1), hence sorted widths (0,1,1,3,3,4). Splitting after width 2 gives p = q = 9. The simultaneous test at m=1, b=4 and h=63 needs 60 ≤ 64 and 2016 ≤ 2016. Equality is allowed in the latter bound.

This produces a height-69 separator. The small-width equivalence would turn failure at height 33 into an exact rational expansion, excluding separation at every height. This proves height-33 separation directly by contradiction.

The module imports `PrimeOrbSmallCut29` and `PrimeOrbFlags29`. Its ordered input paths are in `inputs.json`. Each individual capture used for these inputs was matched to the current source and checked object by SHA-256. The common Prime Orb module names in the input folders had identical object hashes.
