# Liu and the original quaternion marks

Page numbers refer to Baiying Liu, *Two alternative proofs of Artin holomorphy and the extended Riemann hypothesis, with applications*. Run the stable Lean 4.37 check with group `early`.

## Pages 1–50

I put the signed mark on the inputs before Liu's comparison. This gives the following translations in both directions.

- [LiuOpening](LiuOpening.lean) reads the shear on p. 12 with the original theta shear. At either slot the signed coordinate is $k=36(b-a)$. For slots $p,q$, the increase in contact on p. 14 is $(|k_pk_q|-k_pk_q)/2592$. It is positive exactly for opposite orders. The sorted pairs and one fresh dual quaternion recover three original pairs.
- [LiuOpeningVolume](LiuOpeningVolume.lean) expands (4) for integral orders on a common finite partition. Give each edge its coefficient in $C_E-BR/e$, of either sign. For any finite sequence of permutations and comparisons, (4) in these coordinates is equivalent to bounding the total signed change by the weighted leaf sum plus the metric term. The proof cancels the intermediate diagonal and archimedean terms. Liu uses [47, Theorem 8.4] for the arithmetic inequality.
- [LiuOpeningCarry](LiuOpeningCarry.lean) checks the floors on the two selected fibers of p. 13. Write $U=W(D)$ and $V=W(D+S)-W(D)-W(S)$. They are the two coefficients of $W(D+wS)$ with $w^2=0$. For retained height $a$, drop $b$ and $Z$ leaves, the packet and discarded line together cost $a(ZU+bV)+b^2 W(S)$. For $0≤b≤Z$ and $a≥0$, upper bounds $U,U+V≤η$ give $aZη+b^2W(S)$ as an upper bound. Liu uses [47, Lemma 9.6] to send both coefficients to zero.
- [LiuOpeningRow](LiuOpeningRow.lean) shows why p. 25 tests equal **normalized** heights. With self-term $B/m$ and $C+B/m≥0$, the test at $(1,1)$ implies all nonnegative height pairs for this placement, and conversely. The original tagged sum reads the total minus $θ$ times the identity. The Dottie labels select the same prime coefficients for Liu's compact pulse and our Gaussian. The hypotheses for the local order argument are stated in `no_hidden_zero`.
- [LiuOpeningPhase](LiuOpeningPhase.lean) compares p. 29 with the old cyclic turns. The three readings $2d+(2x,-x-√3y,-x+√3y)$ recover $d,x,y$. For $d≥0$ and $x^2+y^2≤d^2$ they are nonnegative. Their mean product cancels the linear terms pointwise. For two zero-sum complex lists, `same_sum` proves exact agreement with Liu's two phases after summation.

## Pages 50–100

- [LiuTriplet](LiuTriplet.lean) expresses the Eisenstein norm of a cubic trace as the squared difference of the two ordered insertions divided by 7776. The paint and dimension recover all three multiplicities. For ninth roots, balance of the last two blocks plus the determinant leaves 011111111 and 211011011. Reinserting the deleted root in the first block distinguishes them.
- [LiuNested](LiuNested.lean) tags that block before adding the three contributions in the original i, −k, j frame. The square-zero coefficient recovers the first block. The other two images occupy complementary planes. The three block totals complete the inverse for arbitrary integer entries.
- [LiuLocal](LiuLocal.lean) and [LiuDetect](LiuDetect.lean) check 27, 143 and 200 vectors for orders 8, 5 and 9. The three tables use integer interval arithmetic. They count admissible vectors, without asserting occurrence at primes. The 14 exceptional ninth-root vectors have 5 distinct readings under +++ and 14 under +−+. Across all 200 the plain frame gives 131 readings and the fresh tag gives 200.
- [LiuBinary](LiuBinary.lean) checks a certificate for the two signed rotors and the matrix on p. 57. This binary tetrahedral group is distinct from the degree-24 field's Galois group.
- [LiuCone](LiuCone.lean) checks the two-channel energy identity and the three-coordinate cone of p. 86. [LiuEleven](LiuEleven.lean) shows exactly which differences escape the eleven nontrivial character columns on the degree-24 cylinder. The missing direction is proportional to class sizes. Restoring the total eliminates it.

## Integer interval checks

For cyclic correlations \(s_j=\sum_i b_i b_{i+j}\), pair opposite powers in the trace times its conjugate. For order five the doubled squared magnitude is \(2s_0-s_1-s_2+(s_1-s_2)\sqrt5\). For order eight the squared magnitude is \(s_0-s_4+(s_1-s_3)\sqrt2\). For order nine it is \(s_0-s_3-2(s_2-s_4)+(s_1-s_4)t+(s_2-s_4)t^2\) where \(t=2\cos(2\pi/9)\) is the root above one of \(t^3-3t+1=0\). Squaring or evaluating the cubic brackets these three numbers between consecutive millionths starting at 2.236067, 1.414213 and 1.532088. The symmetric square counts unordered pairs with repetition. This translation to cyclotomic traces is a written argument. Lean checks the resulting integer bounds, including separation from one by more than 1/5 and a symmetric-square lower bound above 1/25 for mismatches.
