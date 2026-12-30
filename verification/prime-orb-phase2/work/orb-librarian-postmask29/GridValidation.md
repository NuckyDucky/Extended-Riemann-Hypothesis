# Grid validation

Run from this directory with standard Python 3.10+.

```
python -B check_grid.py
python -B check_grid.py --memory
python -B check_grid.py --width 2 --cover 12312312312
```

Each digit assigns one term to ordinary only (1), reflected only (2), or both (3). Use base first, then positive pairs in lexicographic order, then special. This order differs by a permutation from the abstract Lean enumeration. Exhaustive width 2 includes all-shared, empty-side and arbitrary partial overlap. Larger widths use 16 constructed cases including whole-column transfers, plus 128 deterministic samples per width with seed 29+w. Change --samples or --seed as desired.

| w | terms | whole | projected | second cost / capacity | covers | minimum observed s+2n+1 | threshold 2N |
|---|---|---|---|---|---|---|---|
| 2 | 11 | 10 | 1 | 32 / 16 | 177147 | 9 | 8 |
| 3 | 51 | 50 | 1 | 32 / 32 | 144 | 17 | 16 |
| 4 | 227 | 226 | 1 | 32 / 64 | 144 | 33 | 32 |
| 5 | 963 | 962 | 1 | 32 / 128 | 144 | 65 | 64 |

Default elapsed 4.566 s. With allocation tracing 24.965 s, peak traced Python allocations 2.337 MiB, excluding interpreter and process overhead. Custom example cost 14. Script SHA-256 f9869bbdc719269de7d915c361833ecc91b72d2af476b2325e696478ee31d2e9.

## Scope and cross-check

The script constructs independent face arrays, transposes and permutes them for flip, then evaluates matrix entries. Compare CylinderShop.lean lines 22–23 and 43–46, [Fibres](../orb-phase2-29/PrimeOrbFibres29.lean#L50), and [Strips](../orb-phase2-29/PrimeOrbStrips29.lean#L30). The right channel uses bottom(c,a,j,i), so internal i selects face 3 and j selects face 2. For these tables face 3 is constant in c, checked before sampling at c = 0. In-memory negative controls independently reversing either channel order or omitting the face 2 / face 4 swap all failed on the width-3 cell (2,3). Ranks use integer elimination without division. Every cover independently computes whole rank s and right rank n, sufficient for a conservative lower bound. The fixed family check uses only column and row zero to compute projected entries. It does not compute a separating witness.

The costs match [Room](../orb-phase2-29/PrimeOrbTwo29.lean#L68). At m = 1 and h > 0, s+2n+1 ≥ 2N suffices to rule out that room. The overlapping-cover argument charges only columns with no reflected term to s. The draft uses 3 times the number of untouched columns as a weaker bound when N ≥ 8. Width 2 is outside the stated Lean family and fails both fixed budgets.

## Lean source review, pending central check

The chain is OrbPostMask29 plus Mathlib.LinearAlgebra.FiniteDimensional.Basic → OrbMaskGrid29 → OrbMaskGridRank29 → OrbMaskCovers29. No draft imports the toy examples or OrbMaskRank29. Each successor needs its predecessor's checked library and transitive paths. Primary elaboration risks are dependent Pair widths under rewrites in ordinary_at, reflected_at and right_witness, reductions from Label 0/1 to singleton/two-term sums, and implicit subtype Fintype instances in untouched_bound and touched_bound. The rank module relies on simplifying finite sums of indicator functions and identifying the exact rational row span. A source inspection and finite checks cannot certify these Lean elaborations or a universal statement. No build was started for this review.

## Removing the original point-mass shortcut

Written arguments and separate finite checks below. The three Lean drafts and check_grid.py still describe the original grid. The original first face vanishes at a = 0 for every term, so a unit mass at (0,0,0,0) kills the entire list and pairs to 1 with the target. The original example compares room tests only. Here the coordinates are (a,b,c,d) with target [a=c and b=d], as in CylinderRelation.lean lines 25–28.

### Same length, same rank saving, no point mass

Let N = 2^w with w ≥ 3. In the regular terms replace the first coordinate of each of faces 1 and 2 by the constant 1. Keep the other entries and the reflected special term as before. Thus for each positive i,j use u = 1, v = 0 and the four faces

    (1,δᵢ(a)), (1,δⱼ(b)), (1,0), (1,0).

The base uses zero in both delta positions. Every face has absolute entries at most 1, and the last two faces make the ordinary contraction exactly its top matrix. The ordinary list contains the constant J = 1 everywhere and J+Eᵢⱼ for each positive i,j. The value 2 at (i,j) is a sum of products of allowed entries. The signed special term still has u = v = 0 and faces δ₁(a), δ₁(b), −1, δ₀(d). It is independent of the regular terms since it varies with d. All exponents are zero.

The base kills any nonzero one-point separator. The list length is (N−1)²+2. The ordinary rank is (N−1)²+1 by subtraction and evaluation at (0,0). Every coefficient row at the fixed frame x = e₀, d₀ = c₀ = 0 is (ones,ones), of joint rank 1. The reflected special term alone has the original left and right ranks 1, kills x on the left, and keeps the same triangular frame. Thus m = n = b = 1, h = 2 again costs 6 ≤ N and 32 ≤ 4N. The conclusion from PostMask29.by_rank is Separates 5. Two points suffice, with +1 at the origin and −1 at (1,0,0,0).

For every cover at m = 1, even with overlap, count k positive grid columns having any reflected grid term. Each untouched column forces N−1 independent whole rows into the ordinary set. Each touched column contributes its coordinate vector and the constant vector to the reflected right family at every letter by taking i = 0 and j = 1 or 0 in bottom(flip t,c,a,j,i). These directions are independent because the constant vector is nonzero at zero. Thus k > 0 implies n ≥ k+1 and s+2n+1 ≥ 2N+1+(N−3)(N−1−k). For k = 0, s ≥ (N−1)². Either exceeds 2N and rules out the earlier whole-U Room at every positive h and arbitrary b. Adding extra terms cannot remove these forced directions. This comparison includes Fibres.by_rank's separate reflected bases per letter. It does not address other m or the unequal weighted criterion.

Alternatively append one constant term to the original list. Its projected row is independent of (e₁,0), raising ρ to 2 and the cost to 40. The same parameters work from w = 4. At w = 3, h = 3 gives 45 ≤ 48 instead. The replacement above avoids that extra cost.

### Exact, growing minimum support of a separator

To the modified list append the ordinary terms for every nonconstant square-free Boolean monomial of degree at most t in the 4w input bits. Each uses u = v = 0 and one product of the selected bits at each site, empty product 1. This is a legal binary list with the same reflected set and frame. Its length increases by the sum of binom(4w,j) for j = 1 through t. There is no small-list claim here.

The projected rank is exactly ρ = 1 + 2 sum_{j=1}^t binom(w,j) for 0 ≤ t < w. Terms using bits of both first sites vanish on both axes. A nonconstant monomial on just one of these sites gives that monomial on one axis and zero on the other. The remaining terms give (ones,ones). Independence follows by evaluating at zero and then on sets of increasing bit support. Ordinary whole rank can only increase. The sufficient room is 8(ρ+3) ≤ 4N. For t = floor(w/4) and w ≥ 20, the binomial sum including j = 0 is at most (4/3)^w 3^(w/4) = N(16/27)^(w/4) ≤ N/8 by weighting terms by (1/3)^j. Direct integer evaluation also gives room for w = 5 through 19. Use t = 0 for w = 3,4.

Every nonzero integer annihilator of this list has support at least 2^(t+1). For t = 0 the constant equation forces at least two points. Otherwise choose a bit varying across the support, possible by the same constant equation. Both slices are nonzero and annihilate every monomial of degree at most t−1 on the remaining bits, by multiplying by that bit or its complement. Induction gives at least 2^t points on each slice. Equality is attained by fixing b = c = d = 0 and varying t+1 bits of a, with signs (−1)^(number of set bits). Every tested monomial misses a free bit or vanishes. All grid terms are constant there and the special term vanishes. Only the origin contributes to the target pairing, yielding 1. This gives exact minimum support, with unit coefficients, independently of the room argument. It is a support comparison, not an obstruction to separation.

### Additional finite checks

In a separate Python run the modified face tables gave (w,whole,projected) = (2,10,1), (3,50,1), (4,226,1), (5,962,1) by integer elimination after subtracting the base. At width two, all 177,147 overlapping or exclusive cover assignments gave minimum s+2·rightRank+1 equal to 9. Appending degree-one probes gave projected ranks 5,7,9,11. With t = floor(w/4), integer evaluation verified the budget for 5 ≤ w ≤ 20. Alternating witnesses of sizes 2,4,8,16,64 were checked at (w,t) = (3,0),(5,1),(8,2),(12,3),(20,5). Exhaustive Boolean supports in dimensions 1 through 4 over F₂ confirmed the minimum-distance recurrence for every t below dimension. The integer proof above uses slicing directly and does not infer integer annihilation from a modular computation.
