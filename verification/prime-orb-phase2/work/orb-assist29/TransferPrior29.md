# Four-site transfers and prime-row access

## Three transfers on the tetrahedron

**Lean source.** [PrimeOrb.Opposite.adjacent_iff](../../drafts/orb-phase2-29/simultaneous/opposite/PrimeOrbOpposite29.lean.txt#L60) exchanges the identity for forward times back with the identity for cross13 times cross24. [tight](../../drafts/orb-phase2-29/simultaneous/opposite/PrimeOrbOpposite29.lean.txt#L169) turns an exact raw crossing of width at most \(2k\) into two inverse matrices with different reshapes of rank at most \(2^k\). See [index orders](../orb-phase2-29/simultaneous/opposite/Review.md) and the draft record.

**Written arguments.** [Odd](../orb-phase2-29/review/Odd.md#L93) identifies simultaneous intertwiners with multiplication stabilizers and gives \(rs=n\dim(W\cap BZ)\) for adjacent tight pairs. [Unitary](../orb-phase2-29/Unitary.md#L5) forces square dimension over \(\mathbb C\) if separate changes of bases make one opposite contraction unitary. The reviewed sources leave this scaling hypothesis unresolved. I found no applicable finite-cover partition identity or gauge orbit closure result for all three transfers.

## Partial trace and Clifford matrices

**Prior scope.** [Simultaneous](../orb-phase2-29/simultaneous/Simultaneous.md#L197) bounds ranks of blocks of a partially transposed inverse under a tight-subspace assumption. [Review](../orb-phase2-29/review/Review.md#L15) gets a product bound from nonzero coefficient pairing and exact trace duality. [Unitary](../orb-phase2-29/Unitary.md#L29) traces products with adjoints.

**Proposed argument.** For rational blocks \(Z_{bd}=U_bV_d=W_dY_b\), let \(p,q\) be the two inner dimensions and \(r=\mathop{\mathrm{rank}}\nolimits\sum_b Z_{bb}\). Mathlib’s Clifford identity gives the anticommutator through the polar form. Applying it to the two factorizations for \(r\le p+q\), then balancing swapped tensor powers for \(r^2\le pq\), is the lead’s proposal. I found no matching checked application or general rank barrier for the map \(X\mapsto[\sum_{bd}Z_{ib,jd}X_{abcd}]_{ia,jc}\).

## Parity, even rows and dyadic masks

**Lean sources.** [LiuParity](../../../liu-cylinder/LiuParity.lean#L23) gives track, recut, step, prime_step and recovery with all indices. [LiuChecksum.primeWindow](../../../liu-cylinder/LiuChecksum.lean#L71) uses adjacent differences. [carry_eq](../../../liu-cylinder/LiuAveragePhase.lean#L107) connects even rows below \(p^2\). [loss and row_error](../../../liu-cylinder/LiuAverageRows.lean#L136) are average error estimates. [sieve_factor](../../../liu-cylinder/LiuAverageAngularSieve.lean#L30) divides a binomial by a gcd.

**Existing logs.** [EarlyBand.full](../../../orb-cylinder/proofs/EarlyBand.lean#L27) sums marks on an already restricted \((X,2X]\) in one row ([log](../../reports/orb-phase2-29/unexpected/EarlyBand.log)). [MatchedMarks](../../../orb-cylinder/proofs/MatchedMarks.lean#L16) multiplies signs at the same prime before summation ([log](../../reports/orb-phase2-29/unexpected/MatchedMarks.log)).

**Written results.** [OddInverse](../orb-phase2-29/unexpected/OddInverse.md#L17) gives \(O(U/L)\) rows and \(O((U/L)\log(2U/L))\) absolute weight, with lower bounds for general odd support. Finite checks accompany it. [PrimeBarrier](../orb-phase2-29/unexpected/PrimeBarrier.md#L24) separately gives an exponential deterministic scalar-query lower bound on Gaussian prime support for arbitrary bounded labels, or binary labels with stated noise, within its endpoint cap. It permits adaptive nonlinear processing. Its scope excludes conclusions about a particular field selector. A fixed analytic tilt or a same-prime union of masks changes the observations. I did not verify an exact dyadic synthesis under either change.

## Adjacent Gaussian shifts and noncommuting coefficients

**Lean sources.** [LiuAverage.Test](../../../liu-cylinder/LiuAverage.lean#L225) chooses one selector before all permitted shifts. Each shift can have its own support and starting cut. [LiuMoments.interpolant_error](../../../liu-cylinder/research/LiuMomentInterpolation.lean#L186) bounds the error for \(e^{zx}\) on \([0,2h]\) by \(A(h|z|)^n/(2^{n-1}n!)\) assuming modulus at most \(A\) throughout. Its nodes are prescribed there. [GaussianLabels.inverse](../../../orb-cylinder/proofs/GaussianEdge.lean#L173) uses every positive T and all allowed shifts to recover labels at moving endpoints ([log](../../reports/orb-phase2-29/unexpected/GaussianEdge.log)). Neither supplies fixed-variance extrapolation from the allowed neighboring shifts. A center translation by \(v\) at variance \(v\) multiplies the untruncated Gaussian by \(p e^{-c-v/2}\). A proof still has to handle missing mesh centers, changes in support and error amplification before combining carries out to \(e^{3T/2}\).

**Written scope.** [TraceRank](../orb-phase2-29/unexpected/TraceRank.md#L34) bounds the real matrix rank of an ordered quaternion block \(\Re\mathop{\mathrm{tr}}\nolimits(UV)\) by \(4hl\) for inner dimensions \(h,l\). The split must put \(U,V\) on separate sides. [RawLabels](../orb-phase2-29/unexpected/RawLabels.md#L30) uses integral closure for a particular alphabet. The lead’s proposed \(4n(p+q)\) bound for \(\Psi\) uses two Clifford families. I found no checked version for arbitrary legal networks in the sources reviewed.
