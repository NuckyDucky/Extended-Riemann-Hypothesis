# Fixed denominator and cyclic placement

**GREAT NEWS.** The [conditional and closed receipts](../../../reports/orb-phase2-29/depth/PrimeOrbDepth29-1.log) cover both price endpoints at the exact type of `@OrbArithmetic.price_pair`. The conditional input remains `PrimeOrb.Cofinal.Failure`. The closed proof calls it with [Barrier.failure](../schedules/alternate/Fixed.lean). Both keep the existing width restriction and energy drop. They make no independent claim about raw crossing width or unscheduled compression.

## Initial polygon

* [Link](PrimeOrbDepthLink29.lean) encodes only the first endpoint's attainable messages. An injection into `Label w` exists since those messages factor through a vertex state with at most \(2^w\) choices. A local mask on the opposite endpoint rejects messages outside the range. The equality test therefore costs \(w\) bits and the product of all masks preserves separability. This also handles an empty attainable set.
* [Rotate](PrimeOrbDepthRotate29.lean) fixes \(N=4K\), groups vertices in pairs according to \(\lfloor j/2\rfloor\) and rotates this entire block by one common offset. A chord of separation \(d\) costs \(d(N-d)\) per bit. For every terminal, the sum of these fees over all offsets is \(M=(N^3-N)/6=(32K^3-2K)/3\). An internal chord has rotation-invariant cost at most \(2K^2\), bounded by the same mean. Summing over the at most \(N\) dart constraints gives one rotation of total cost at most \(M\).
* [Initial](PrimeOrbDepthInitial29.lean) verifies that the nonlegs and legs count each dart once. Their first shared vertex-side accounting gives at most eight incidences, the flipped endpoints at most eight and the terminal at most one. Initial load is at most \(17w\), including both ends of a loop. The proof gives the exact partition on encoded inputs and energy at most \(Mw\). No condition on the flip at the legs was needed. The subsequent induction retains the original \(32w\) allowance.

## Count and price

Write \(J=\lfloor4K^2/268\rfloor+1\), \(k=\lfloor w/J\rfloor\) and \(h=\lfloor MJ/2\rfloor+1\). The strict energy threshold follows from the checked Energy.least. The [descent](PrimeOrbDepth29.lean#L28) spends \(i\lfloor k/D\rfloor\) list bits at remaining depth \(i\), with the same \(D\) in every recursive call. A noncrossing leaf is reached at positive depth, since depth zero contradicts the strict energy bound. Its one increment eventually pays for the linear number of pieces. Precision uses \(R=(2C+A)J+1\) and child multiplier \(\lfloor(2R+7)/J\rfloor+A+3\). The existing child size constant is unchanged.

The [clipping proof](PrimeOrbDepth29.lean#L168) accepts arbitrary count exponent \(d\) with \(12000Kw+d+2\le(12000K+3)w\). Taking \(d=2w-1\) leaves enough room for the two linear edge corrections eventually. The final count stays within \(2^{2w}\). The [sharp list criterion](PrimeOrbDepth29.lean#L108) is
\[
  h\lfloor k/D\rfloor<2w \text{ eventually}
  \quad\Longleftrightarrow\quad
  D\ge\lfloor h/(2J)\rfloor+1.
\]
Necessity uses arbitrarily large multiples of \(JD\). This is minimal for the stated count inequality at fixed depth. It need not be optimal for every legalization strategy.

[Failed patches](PrimeOrbDepth29.lean#L209) supply tests with exactly this least denominator, bounded in Lean by \(3K^3+1\). For example, \(K=42\) gives \(J=27\), \(M=790244\), depth \(10668295\) and denominator \(197562\). The earlier [Fast](../PrimeOrbFast29.lean) generic energy coefficient was \(256K^3\) and its depth here was \(256048129\), with divisors doubling recursively. This example compares parameter formulas only.

## Longer construction, proved here on paper only

The existing CanExpand stub condition also gives a route to \(10K^3w\) by changing the initial construction. Keep one nonleg constraint per two-dart flip orbit. This suffices since the reverse equation follows by swapping the coordinates. Fixed darts have fee zero. Each retained edge costs at most \(4K^2\) per bit, so charge at most \(2K^2\) to each of its two darts.

For a vertex with \(d>0\) legs choose a site among its own terminals minimizing the sum of fees to those terminals. These choices are distinct by injectivity of the leg map. Assign zero-leg vertices distinct unused sites. For \(d=0,1,2,3\), the combined terminal and nonleg charge per vertex is bounded respectively by \(8,6,8,10\) times \(K^2\). For four legs, write the cyclic gaps as \(g_i\) with sum \(4K\). The four adjacent fees sum to \(16K^2-\sum g_i^2\le12K^2\), and the two diagonals add at most \(8K^2\). Averaging the four choices of a center therefore gives at most \(10K^2\). The fee bound is sharp for this model of one direct width-\(w\) strand per terminal. Take \(K\) all-leg vertices, giving vertex \(j\) the terminals \(j,j+K,j+2K,j+3K\) on the \(4K\) sites. Between successive terminals the sum of its four chord fees is concave, since each separation taken modulo \(4K\) is affine there and the fee is continuous across a wrap. Its minimum occurs at a terminal and equals \((0+3+4+3)K^2\). This argument only bounds the direct placement construction. It allows no replacement of those equality constraints by a different network. Total load in the upper bound is at most five ports per site counting a terminal and both ends of any loop. The w-bit mask construction still applies.

The checked result above retains both flip orientations, needs no fixed-leg hypothesis, and achieves \((32K^3-2K)w/3\). The paper variant is a different supplier with a stronger hypothesis already available at CanExpand. Its smaller coefficient is absent from the checked endpoints.

## Evidence

The successful guarded checks used the same ordered upstream roots as Fast, recorded in `Base.json`, plus the immediately preceding private receipts in order. The five receipts have matching source and object hashes and ordered library roots. The working Lean 4.37.0 checks print only `propext`, `Classical.choice` and `Quot.sound`. There was no clean rebuild of external dependencies.

The [direct kernel-environment traversal](PrimeOrbDepthAudit29.lean) counts declarations reached through types and bodies. It passed with 89,040 including the conditional root, requiring 32 suppliers and excluding all Barrier, Slots and Schedule declarations. The closed count is 93,568 including its root. Its entire increase consists of the 4,527 additional declarations reachable from Barrier.failure and the closed root itself. Both closures have zero missing declarations. The audit excludes 25 specified names, the Fast namespace and the old Polygon.Approx.exact_expansion. The similarly named Grammar.Params.Correct.exact_expansion appears only in the scheduled branch. The first audit draft had a monad mismatch. The second matched both unrelated exact_expansion endings. The final draft distinguishes them by their parent namespace.

The separate research-engine workflow still lists five receipts against four loaded modules. The price module matches, but the project index has not yet caught up to the final audit module. A later status check showed the monitor waiting on its shared memory limit. I did not start a catalogue graph audit on the previous revision. All traversal counts here are from the successful Lean check itself. The project ID for a later catalogue comparison is `depth-4d8bc95490`, module `PrimeOrbDepth29`.
