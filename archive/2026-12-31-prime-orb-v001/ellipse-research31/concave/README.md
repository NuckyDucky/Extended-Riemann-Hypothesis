# Closed rows at period one

[Alt31.lean](Alt31.lean) was checked by the shared Lean 4.37.0 gate. [Check3.log](Check3.log) records seven axiom reports, all using only propext, Classical.choice and Quot.sound. The first two logs are development failures. Source SHA-256 08DC3F7C8EB0497C1C10E4094A8FE72805563E84EB95BF4478F9416DDD3D8C4F. Lean commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d. Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a. Gate pid 83516, 2.219 s wait, 971.46 MiB resident peak and 3219.68 MiB commit peak. No independent full graph audit claimed here.

## Argument

Write L_j = sqrt(X−23j²/16) on the real rows and R_j = (−1)^j times the symmetric alternating sum through j. Then R_0 = L_0 and R_{j+1} = 2L_{j+1}−R_j. The invariant is R_j ≤ L_j and R_j ≥ L_{j+1} when that row exists. The induction uses L_j+L_{j+2} ≤ 2L_{j+1}, obtained by squaring and dropping the nonnegative (L_j−L_{j+2})². Also L_j−R_j ≤ L_{j−1}−L_j ≤ B with B² = 23(2N+1)/16. As L_N ≤ B, the absolute symmetric sum is at most B. This is E31.altLength_le. With one full unit of rounding on each row, E31.cutoff24 and E31.one_weighted recover the reviewed large-input estimate.

A stronger discrepancy follows from the row centers. Let a,b be the endpoints and let u = ceil(a)−a and v = b−floor(b). Then the count minus length equals 1−u−v, of absolute value at most 1−|u−v|. Meanwhile u−v differs from −(a+b) by an integer. Here −(a+b) = (3s+4[s even])/4. Thus the costs by s modulo 4 are at most 1, 3/4, 1/2, 3/4. This includes singleton and empty integer intervals. E31.closed_row_cost proves the bound. E31.cost_total sums these costs on −N through N to at most 1+3N/2. In fact equality holds for N congruent to 0 or 1 modulo 4 and the deficit is 1/2 otherwise.

For N≥6, B ≤ 35N/48 and 2√X ≥ 115N/48. Hence 1+3N/2+B ≤ 2√X by E31.cutoff6. E31.one_closed proves the full complex row sum bound for period one, reducing the required positive integer cutoffs to 1 through 51. The written leading constant after division by two is 3/√23 with an additive O(X^(1/4)) term. No ideal classification is needed. The lattice-to-row identification and small inputs are separate modules. Integration must deduplicate the row definitions shared with the other files.

## Discovery and limits

The shared preflight, MCP start guide and Night prior query for alternating sum antitone preceded the proof. The latter returned no matching previews. Structural searches included Real.sqrt in mathlib437 and alternating, with history, get and equivalents for ID 2583830. MirrorRow.alternating concerns a fixed twelve-term squared correlation identity. It does not supply the finite-length monotonicity used here. [Discover.json](Discover.json) records the loaded CRT seed with no bridges. The first [inverse bridge](Bridge.json) uses other_balance in the nonprincipal case of exists_rule through from_other. It needs an appropriate representation and prime assumptions and supplies a Balance, unrelated to the real endpoint rounding. None of these searches establishes novelty.

A further written application for odd c≥3 uses the rounded remainder j=|c−2t|≥1. With cost r_s above, 2j r_s−j² ≤ 2 r_s−1. Thus the aggregate row rounding estimate in section 1.3 of the review can decrease to (2N+1)c/2+(N+1)/(2c). Even c retains (2N+1)c/2. These refinements are separate from the checked period-one proof.
