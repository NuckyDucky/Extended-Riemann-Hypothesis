# Liu and the original quaternion marks

Page numbers refer to Baiying Liu, *Two alternative proofs of Artin holomorphy and the extended Riemann hypothesis, with applications*. Run the stable Lean 4.37 check with group `early`.

## Pages 50–100

- [LiuTriplet](LiuTriplet.lean) expresses the Eisenstein norm of a cubic trace as the squared difference of the two ordered insertions divided by 7776. The paint and dimension recover all three multiplicities. For ninth roots, balance of the last two blocks plus the determinant leaves 011111111 and 211011011. Reinserting the deleted root in the first block distinguishes them.
- [LiuNested](LiuNested.lean) tags that block before adding the three contributions in the original i, −k, j frame. The square-zero coefficient recovers the first block. The other two images occupy complementary planes. The three block totals complete the inverse for arbitrary integer entries.
- [LiuLocal](LiuLocal.lean) and [LiuDetect](LiuDetect.lean) check 27, 143 and 200 vectors for orders 8, 5 and 9. The three tables use integer interval arithmetic. They count admissible vectors, without asserting occurrence at primes. The 14 exceptional ninth-root vectors have 5 distinct readings under +++ and 14 under +−+. Across all 200 the plain frame gives 131 readings and the fresh tag gives 200.
- [LiuBinary](LiuBinary.lean) checks a certificate for the two signed rotors and the matrix on p. 57. This binary tetrahedral group is distinct from the degree-24 field's Galois group.
- [LiuCone](LiuCone.lean) checks the two-channel energy identity and the three-coordinate cone of p. 86. [LiuEleven](LiuEleven.lean) shows exactly which differences escape the eleven nontrivial character columns on the degree-24 cylinder. The missing direction is proportional to class sizes. Restoring the total eliminates it.

## Integer interval checks

For cyclic correlations \(s_j=\sum_i b_i b_{i+j}\), pair opposite powers in the trace times its conjugate. For order five the doubled squared magnitude is \(2s_0-s_1-s_2+(s_1-s_2)\sqrt5\). For order eight the squared magnitude is \(s_0-s_4+(s_1-s_3)\sqrt2\). For order nine it is \(s_0-s_3-2(s_2-s_4)+(s_1-s_4)t+(s_2-s_4)t^2\) where \(t=2\cos(2\pi/9)\) is the root above one of \(t^3-3t+1=0\). Squaring or evaluating the cubic brackets these three numbers between consecutive millionths starting at 2.236067, 1.414213 and 1.532088. The symmetric square counts unordered pairs with repetition. This translation to cyclotomic traces is a written argument. Lean checks the resulting integer bounds, including separation from one by more than 1/5 and a symmetric-square lower bound above 1/25 for mismatches.
