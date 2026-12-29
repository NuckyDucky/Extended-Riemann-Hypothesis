# Quadratic whole rank with one projected row

Written derivation and finite checks only. Use [PostMask29.by_rank](OrbPostMask29.lean#L107) and the exact channel order in [Fibres](../orb-phase2-29/PrimeOrbFibres29.lean#L50). Put N = 2^w, w ≥ 3, m = n = b = 1, h = 2, d₀ = c₀ = 0, x₀ = e₀. All term exponents are zero. Write eᵢ(a) = [a=i].

## Binary list of length r

Choose any L = r−2 distinct pairs (i,j) with 1 ≤ i,j < N, so 2 ≤ r ≤ (N−1)²+2. Use disjoint S,T.

* S contains a base term and one term per pair. Each has u = 1, v = 0. Tabulate the two internal rows in order for each face, suppressing the unique last index. The four faces are (e₁,eᵢ), (e₀,eⱼ), (1,0), (1,0). For the base term replace both second entries eᵢ,eⱼ by zero.
* T has a single term with u = v = 0 and faces e₁, e₁, −1, e₀.

All entries are signed binary. The sole ordinary channel per S term gives E₁₀ or E₁₀+Eᵢⱼ by the top matrix product. The whole rank is L+1 by subtracting the base row. Each projection reads column zero and row zero, giving (e₁,0), hence ρ = 1. This whole rank is maximal for projected rank one at this mask, since the kernel consists exactly of the (N−1)² interior coordinates. Full contractions also remain independent. Each S contraction is its top form independent of the last two letters, whereas T varies with the fourth letter at the first two letters (1,1).

The reflected term gives left(:,0) = e₁ and right(:,c) = −e₁ for every c. Thus both ranks are exactly one and x₀ kills left(:,0). The pivot is nonzero, and triangular zeros are vacuous. The first room costs 6 ≤ N. The second costs 32 ≤ 4N after projection, giving Separates 5 t. With the same parameters and cover, whole rank costs 8(L+4), strictly too large iff L > N/2−4. Width three needs just one pair. At L = 0 there is no rank drop. At width two the chosen projected budget fails.

## Full grid withstands any cover at m = 1

For L = (N−1)² consider any new cover, including overlaps. Let k count distinct interior column indices j among grid terms moved into the reflected set. Every untouched column forces all N−1 of its grid rows into the ordinary set, so s ≥ (N−1)(N−1−k). If k > 0 the reflected right channels include e₀ and every touched eⱼ, since right uses face 2 at the varying letter times face 3 at the fixed letter, whose internal coordinate zero is constantly one. Thus n ≥ k+1 regardless of the fixed letter. Consequently

    s+2n+1 ≥ 2N+1+(N−3)(N−1−k) > 2N.

For k = 0 already s ≥ (N−1)² > 2N for N ≥ 4. Hence [Fibres.by_rank](../orb-phase2-29/PrimeOrbFibres29.lean#L64) cannot meet its second room at m = 1 even allowing arbitrary positive b,h. This concerns that sufficient condition only. Other m and other separation arguments are outside the comparison.

## Independent integer and rational checks

Generated top rows from the two face coordinates and formed the projection by concatenating the first column and first row. Sparse exact elimination over Python Fraction gave (N, whole rank, projected rank, right rank with all S terms reflected) = (4,10,1,4), (8,50,1,8), (16,226,1,16), (32,962,1,32). All projected rows agreed entrywise. At N = 4, enumerating all 1,024 partitions of the ten ordinary terms gave minimum s+2·rightRank+1 equal to 9 > 8, ignoring the extra T term and left ranks for a conservative lower bound. This small stress case tests the obstruction only.
