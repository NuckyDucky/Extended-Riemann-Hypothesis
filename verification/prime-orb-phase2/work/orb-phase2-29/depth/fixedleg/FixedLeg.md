# Fixed legs, interval charges and the actual price proof

**GOOD NEWS**  [Leg.closed](PrimeOrbLeg29.lean) has the exact type of `@OrbArithmetic.price_pair`. It applies [Leg.pair](PrimeOrbLeg29.lean) to the existing `Barrier.failure`. The conditional proof accepts only `Cofinal.Failure`. The preceding [Depth proof](../Depth.md) is unchanged. These are local Lean 4.37 checks with shared inputs.

## Placement and energy

Let \(N=4K\), with \(s\) distinct fixed legs and \(|V|\le K\). [Leg.sites](PrimeOrbLegSites29.lean) chooses a distinct site for each vertex, selecting one of its own terminals whenever present. An edge at distance \(x\) costs \(x(4K-x)\) per bit.

For four terminals in cyclic order the four gaps sum to \(4K\). The tangent \(x(4K-x)\le K^2+2Kx\) bounds their total by \(12K^2\). The other two unordered pairs each cost at most \(4K^2\). Summing over both endpoint orders and dividing by four gives a center costing at most \(10K^2\). With \(1\le d\le3\) terminals any terminal costs at most \(4(d-1)K^2\). The uniform bound is \(2(d+1)K^2\).

[Leg.initial](PrimeOrbLegOrbits29.lean) retains one representative per nontrivial flip orbit. Fixed nonleg constraints become local masks. If there are \(r\) retained pairs then \(2r+s\le4|V|\), since every designated dart is fixed. The existing width-\(w\) signal code therefore gives

\[
E\le 2K^2(2r+s+|V|)w\le10K^3w.
\]

The **sharpness argument on paper** concerns this cost model with one width-\(w\) wire per terminal. Use all legs, grouped as \(j,j+K,j+2K,j+3K\), \(0\le j<K\). Between successive terminals the sum of their four chord costs is concave in the center position. Each endpoint costs \(10K^2\), so no center improves this sum. Distinct centers \(j\) attain equality simultaneously. Other encodings may have a different cost.

## Threshold and denominator

[Leg.child](PrimeOrbLegChild29.lean) proves that each cyclic interval charge and each site load is nonincreasing while energy drops by at least \(2k\). In the indicator word of an interval on four ordered endpoints, the alternating patterns are impossible. This is the only obstruction to bounding each smoothing by the crossed pair. The current numerical threshold uses the site bound \(5w\), leaving the sharper interval invariant available for further refinements.

For \(q(n)=\lfloor n^2/4\rfloor\), use [Leg.limit](PrimeOrbLegCut29.lean)
\[
J=1+\max\left(\left\lfloor\frac{3q(N-2)}{968}\right\rfloor,
                \left\lfloor\frac{3q(N-1)}{983}\right\rfloor\right),\qquad k=\lfloor w/J\rfloor .
\]
Charge the two endpoints once each and delete them before counting light pairs. If the right endpoint is outside the polygon only one endpoint costs anything and only one is deleted. The decoder budget is \(\lfloor998w/3\rfloor\), leaving \(\lfloor k/3\rfloor\) spare bits. This gives \(968=998-3\cdot10\) or \(983=998-3\cdot5\). The previous \(1+\lfloor q(N)/268\rfloor\) always dominates this choice by `Leg.smaller`. At \(K=1003\) the old threshold is 15016 and the new threshold is 12459.

The strict depth and list inequalities use
\[
h=5K^3J+1,\qquad D=\lfloor h/(2J)\rfloor+1\le\lfloor(5K^3+1)/2\rfloor+1.
\]
[Leg.list](PrimeOrbLeg29.lean) proves that this is the least positive denominator making \(h\lfloor k/D\rfloor<2w\) eventually. This is a uniform depth calculation. It does not assert optimality over other recursion trees.

[Leg.rule](PrimeOrbLegChild29.lean) tracks the amplified first table separately. The other three remain bounded by one. With \(R=(2C+A)J+1\), child size uses \(C+\lceil(2R+7)/J\rceil\), child precision uses \(A+2+\lceil(R+7)/J\rceil\). [Leg.height](PrimeOrbLeg29.lean) iterates these values explicitly. The test height can still be very large.

## Verification

`Base.json` records the 22 input library roots. `Receipts.json` checks all six sources, objects and ordered library lists. The successful logs are [sites](../../../../reports/orb-phase2-29/depth/fixedleg/PrimeOrbLegSites29-2.log), [orbits](../../../../reports/orb-phase2-29/depth/fixedleg/PrimeOrbLegOrbits29-2.log), [cuts](../../../../reports/orb-phase2-29/depth/fixedleg/PrimeOrbLegCut29-2.log), [child](../../../../reports/orb-phase2-29/depth/fixedleg/PrimeOrbLegChild29-1.log), [price](../../../../reports/orb-phase2-29/depth/fixedleg/PrimeOrbLeg29-2.log) and audit. The sites log has a cosmetic unused simplifier argument.

The [direct audit](PrimeOrbLegAudit29.lean) traverses declaration types and bodies. Including roots, the conditional proof reaches 89,102 declarations, the closed proof reaches 93,629, both with zero missing. The conditional proof has no Barrier, Slots or Schedule dependency. The closed proof adds exactly the 4,526 declarations contributed by `Barrier.failure` and the closed root. The older grammar expansion occurs only on that branch. The printed axiom sets are contained in `propext`, `Classical.choice`, `Quot.sound`. No independent replay or new source of schedule compression is claimed.
