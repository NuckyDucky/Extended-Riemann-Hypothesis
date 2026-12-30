# Matching after interpolation, with further deletions

Fix a positive width \(w\) with Tests \(C,D,w\). Put \(N=2^w=kn\), take a list \(t\) of \(r\) terms, and let \(b_j\) be arbitrary real coefficients. Use a Toom plan of cost \(m\) valid for all four tables of each term, as in [Plan](../../../../drafts/orb-phase2-29/PrimeOrbToom29.lean.txt). For example, for Small \(B\) terms and \(Bw\le2^g\), the [near schedule](../../../../drafts/orb-phase2-29/PrimeOrbToomNear29.lean.txt) proposes
\[
 m\le 2^{g+2\lceil \log_2 g\rceil+32}
\]
with the natural-number logarithm convention in the Lean source.

Let \(E\) be any additional set of erased entries of the four-site tensor. Assume
\[
 (rm+|E|)\,2k\le 2^{\lfloor w/D\rfloor}.
\]
Write \(Q=2^{(C+4)w}\) and \(W=2\cdot 2^{Cw}(n\,2^{w-1})^2\). Then \(Q=2k^2 W\). Outside \(E\), there is a matching \(M\) with \(2|M|>kN\) such that **at every matched entry, for every integer \(z\)**,
\[
 \left|X(q)-\sum_j b_j\,\mathop{\mathrm{read}}\nolimits(t_j)(q)-Qz\right|
       >\frac1W=\frac{2k^2}{Q}.
\]
Here \(X\) is the crossed target. The two pair projections are each injective on \(M\). The usual inverse-modulus tolerance \(1/Q\) follows immediately. The assertion includes \(C=0\).

## How the argument works

Suppose a set \(S\) of pair labels covers the bad entries outside \(E\), meaning that each such entry has at least one of its two pairs in \(S\). Suppose \(2|S|\le kN\).

1. Partition the first alphabet into \(k\) sets of size \(n\). Some part \(A\) meets at most \(N/2\) members of \(S\) in its first coordinate. Remove from the second alphabet the second coordinates of these members. Choose exactly \(N/2\) of the surviving letters as \(F\). Then \(A\times F\) is disjoint from \(S\).
2. Apply the plan to each original term. This produces \(rm\) binary terms with the property that killing all of them kills the original list. Append one binary point indicator for each member of \(E\). These \(|E|\) entries pay no interpolation multiplier.
3. Encode first letters injectively in \(k\times A\) and second letters injectively in \(2\times F\). For every pair of tags make one restricted binary copy of each listed term. Both first coordinates must have the first tag and both second coordinates the second tag. This costs exactly \(2k(rm+|E|)\) terms. A single application of Tests supplies an integer mark. The crossed target is the sum of the restricted targets, so one tag pair has nonzero target evaluation. Transport that part of the mark. The encoding is injective within the chosen tags and preserves the pointwise bound. The mark \(f\) is supported in \((A\times F)^2\), vanishes on \(E\), kills the original list, and sees the target.
4. The absolute mass is at most \(2^{Cw}(nN/2)^2=W/2<W\). Since \(Q\) is a multiple of \(W\), an approximation by a multiple of \(Q\) within \(1/W\) is also an approximation by a multiple of \(W\) within \(1/W\). Mask the target and the entire list to zero on all failed entries for modulus \(W\). The mark already vanishes there. All pairings are unchanged. The strict detector in [DirectProbe](../../../orb-publication28/DirectProbe.lean) forces the target pairing to vanish, a contradiction.
5. The cover inequality \(2|S|>kN\) now holds for every cover. The published Hall argument applied to the graph with \(E\) removed yields the matching.

Only the size of the surviving rectangle is used in step 4. The same proof works with tolerance \(1/U\) for any integer \(U>2^{Cw}(nN/2)^2\) dividing the modulus.

## A further written strengthening

The same rectangle yields the larger nonstrict threshold **\(4k^2/Q\)** against the original modulus. This last strengthening does not require \(Q\) to factor. Set \(H=2^{Cw}\) and \(R=(nN/2)^2\). For any cover \(S\) as above and any chosen integers \(z_q\), write \(\epsilon_q=X(q)-\sum_j b_jg_j(q)-Qz_q\). The witness supplied before the detector gives
\[
 \sum_q f(q)\epsilon_q=\sum_q f(q)X(q)-Q\sum_q f(q)z_q.
\]
This is a nonzero integer since the first sum on the right is nonzero with absolute value at most \(HR<Q\). It follows that
\[
 \sum_{q\in(A\times F)^2\setminus E}|\epsilon_q|\ge 1/H.
\]
The integers \(z_q\) can be chosen separately to minimize each absolute error. There are at most \(R\) terms in this last sum. At least one entry outside the covered pairs and outside \(E\) therefore has distance at least \(1/(HR)=4k^2/Q\) from the nearest allowed multiple. The same Hall argument gives a matching at that threshold. The inequality is nonstrict for a reason. With \(w=1,\ k=2,\ C=0\) and an empty term list, \(HR=1\). Every target entry has distance at most one, so a strict improvement at this threshold would fail.

The edge example can use Tests \(0,2,1\), whose list cap is one. For the empty list, use any diagonal cell. A single legal term at width one has at least one internal width zero. Group sites as 12 against 34 when the second width is zero, or 14 against 32 when the first is zero. The target becomes the identity on four labels and the reading is an outer product \(p q^T\). Each entry of q is an integer of absolute value at most two since the only remaining internal summation has at most two terms. A zero diagonal entry allows its cell mark. Otherwise two distinct entries of q have the same absolute value. In the row of one of their labels, put one at the diagonal and the suitable sign in the other column to cancel the reading. This sees the target with height one. The empty-list matching example therefore satisfies the test hypothesis too.

Except when \(C=0,w=1,k=2\), the same \(4k^2/Q\) threshold can be made **strict**. Suppose every residual on the rectangle outside \(E\) has absolute value at most \(1/(HR)\). The nonzero integer above then has absolute value one, and the mark must saturate all \(R\) cells with magnitude \(H\). For \(H>1\) the integer is divisible by \(H\), which is impossible. For \(H=1\) its parity is the parity of the number \(nN/2\) of diagonal cells, since each such cell contributes a sign and \(Q\) is even. The integer \(nN/2\) is even except in the edge case just described.

## Implementation and prior comparison

[OrbRowCover](../../../../../liu-cylinder/research/prime-orb/comparison/OrbRowCover.lean) expands the four digit tables before invoking Tile.rectangle. The call to Erasure.avoid inside that rectangle takes the empty set. [OrbErasure](../../../../../liu-cylinder/research/prime-orb/comparison/OrbErasure.lean) has the additive erasure cost for a separate result. [OrbMatching](../../../../../liu-cylinder/research/prime-orb/comparison/OrbMatching.lean) applies Hall to Rows.many. The earlier matching review concerns MatchProbe in its own import group. It does not check the new statement.

[PrimeOrbToomMatch29](../../../../drafts/orb-phase2-29/simultaneous/toom/PrimeOrbToomMatch29.lean.txt) adapts the needed cell, tile and Hall arguments within the DirectProbe environment. The restriction uses AxisTables.capacity, which still relies on the original constructor inequality. The plan's recovery condition is applied to the transported witness. Calling the ordinary lift alone would discard the support requirement. The written proof is conditional on the plan and the tests. The private Lean draft awaits verification with the parent schedule.
