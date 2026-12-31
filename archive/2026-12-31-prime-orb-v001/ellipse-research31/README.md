# The two ellipses and the growing cylinder

31 December 2026 · Private research report · Lean 4.37.0

The arithmetic calculation has an exact sharp bound for every period. Recombining the two logarithmic rows at each product removes every mixed prime base. A second moment at a cube recovers the turn weight even when the original area vanishes. On the Super Zeta side, one sequence of expanding circles recovers every upper quartet root. The statements below distinguish these coefficient identities, bounds and recovery theorems.

Start with [recovering a cancelled root](review-session/growing/Recovery.md), [the growing cylinder](review-session/growing/Cylinder.md), [the arithmetic comparison](review-session/Reply.md) with [its corrections](review-session/holistic/Review.md), [the cube identity](review-session/Hidden.md) or [the research handoff](DOTS.md). The estimates below use the original positive integer norm, inclusive cutoffs and all ordered signed representations.

## 1. Formal results and evidence

The [statement index](index/README.md) links every current module to the full statements, inputs, source, checks and printed axiom reports. [Index.json](index/Index.json) records all 80 source paths here. Deduplicating identical sources leaves 76 modules with 1,201 explicit declarations including 923 theorems and five lemmas. These numbers count declarations in their own source contexts. Separate files can reuse names. The 719 axiom reports after source deduplication cover 716 local theorem reports, one local definition and two imported reports. A further 212 proofs have no individual axiom report. The [log inventory](index/Logs.md) separates 86 matched captures, 62 unsuccessful logs and an incomplete early Perturb31 capture whose source was unavailable. The final Perturb31 check printed the six individual names.

The separate [integer-grid project](../hex-final31/Report.md) and [its verification](../hex-final31/Verified.json) cover MellinFilter31, RawHankel31 and UnitGrid31. They supplied the measurements and the first recovery proof. The external comparison pin is outside the local declaration count. A module check, the printed axioms of a named result and an audited transitive dependency path have distinct scopes.

## 2. Main improvements

### A common lattice, a full product and its powers

* [Rows31](rows/README.md) cancels the two even cosets, including the origin. The remainder satisfies \(16n=(3s+4[2\mid s]+8k)^2+23s^2\) with opposite signs on even and odd rows. Turning to odd diagonals gives \(24n=(6s-j)^2+23j^2\). A reflection kills the multiples of three. Sections 5–7 below give the resulting bounds, the harmonic transfer and the correction at prime squares.
* [Joint support](double/README.md) uses the total multiplicity of nonprincipal split primes. Among represented norms, multiplicities zero, one and at least two give the first form alone, the second alone and both, respectively. In the last case \(4|a|\le m\). Every positive multiple of 23 as exponent gives both or neither for \(2^n-1\). The [written density proof](review/Mersenne.md) bounds all exponents up to \(X\) represented by either form by \(O(X(\log\log X)^4/(\log X)^{9/10})\). [Testing all divisor indices](review/MersenneAll.md) clarifies exactly which necessary test attains that order.
* [The split and turn comparison](openai/Specialization.md) gives the oriented local weights \(A(p)/4,B(p)/4\) at \(p>23\), before the common prime weight. [The source path](openai/LeanPaths.md) tracks the choice of a fresh map on algebraic integers and the integral carry. [The cyclic calculation](openai/Cyclic.md) explains how a nonreal extremum can be read on the identity side.
* [The triangle](tools/Quaternion.md) at \(dr=n>1\) has zero zeroth moment and determinant equal to minus the square of the first moment. The prime-power normalization uses \(\log p\). At the sixth power the tilt \(-1\) second moments are \(40,52,64\) times \(\log^2p\) for swap, turn and identity. At \(23^j\) the second moment is \((1-\theta)(2j-1)\log^2 23\). [The independent review](review-session/unexpected/Review.md) checks why the power three is minimal for the support test.
* The [joined cube formula](review-session/Hidden.md) puts the result back into the original weight. For \(\Delta=\Lambda_0-\Lambda_1\) and \(P(n)=M_2(1,n^3)/(2\log n)\) with \(P(1)=0\), we get \(P(n)=3\log p\) on positive turn powers and zero elsewhere. For every finitely supported real weight,
\[
 \sum_n\Delta(n)W(n)=\sum_n P(n)\bigl(W(n)-W(n^3)\bigr).
\]
  The [checked consumer](index/modules/CubeRead31.md) includes the vanishing claims and the finite reindexing.
* [The Dottie mixture](tools/Dottie.md) gives \((2+\delta^2)u+(\delta^2-4\delta)v\) at orders \(u,v\), up to the stated normalization. At equal positive orders this is \(2(1-\delta)^2u\). [Split weight](tools/Range.md), [transfer](tools/Transfer.md) and the [fixed-width argument](review-session/holistic/Boundary.md) identify the detectable orders and all scale assumptions. For fixed \(J\) under the analytic hypotheses there, absence of unequal-order zeros to the right of the line gives positive excess of order \(b^{-J-49}\) at every fixed width. A finite normalized limsup at one such width forces that absence. The [referee note](review-session/BoundaryReview.md) gives the compact-width strengthening.
* [The principal filter](principal/Note.md) has exact weights zero below \(R\), one from \(R\) through \(2R-1\), and error at most \((32/49)^R/8\) from \(R\) onward. [The compact calculation](tools/Compact.md) separates the cost of evaluating a signed sum from its magnitude.

### From the last four readings to one expanding disk

[The finite annihilator](tao/Readme.md) and the [integer-grid argument](../hex-final31/Report.md) separate the algebra of finite modes from the infinite Mellin remainder. [The uncertainty check](review-session/recheck/Uncertainty.md) finds error \(6.39846\,10^{-17}\) for readings 200–203 even though the numerical radius of that answer is below \(6.2\,10^{-62}\). [The final-entry identity](review-session/last-tag/README.md) gives the exact one-entry sensitivity. [The gain calculation](review-session/gain/README.md) separates shared scaling and drift.

For the unit-coupling relative Mellin correction, write \(G(q)=\sum_{k\ge0}F(k)q^k\) near zero and continue it meromorphically. The [joined theorem](review-session/growing/join/Join31.lean) proves existence and supplies one increasing sequence \(R_j\uparrow1\) working for every such continuation and all indices. With \(M\) the circle average,
\[
 u_j=\bigl(M(R_j)-M(R_{j+1})\bigr)^{-2}.
\]
The [error theorem](review-session/growing/mean/Observed31.lean) cancels a common error series absolutely convergent on the outer circle, including any finite edits. The [weighted square-sum theorem](review-session/growing/lean/Perturb31.lean) identifies precisely those polynomials that annihilate all exposed nodes. These are statements about a whole sequence. The unit circle is a natural boundary by the written argument in [Cylinder](review-session/growing/Cylinder.md).

The first three pole radii bracket the second between 0.4 and 0.5. [Ray quadrature](review-session/growing/Rays220.json) with bounded infinite tails and a [separate rectangle check](review-session/growing/contour-review/Review.md) give \(u_1=5.869560377347614+2.544885766885709i\) to the digits shown. The coordinate moment has numerical radius below \(6.5\,10^{-201}\) before rounding. That evaluation uses the analytic kernel directly.

[The fit](review-session/growing/Prefix.md) begins at zero and adds one outer product to the accumulated matrix per new height. Combining the amplitude and phase cancels the leading log displacement under the stated branch condition. [Blend31](index/modules/Blend31.md) checks that algebra. The [written rate proof](review-session/growing/review/CausalReview.md) treats the finite estimator and its hypotheses. [Selection](review-session/growing/Selection.md) records automatic radii and an equal-weight alternative with no radius input. With the same measured coefficients through 203, degree two attained \(5.128\,10^{-19}\) absolute error and degree ten attained \(1.848\,10^{-53}\) for the second root. Through 320 the latter error fell below \(7.35\,10^{-83}\) while the tenth-root error was about \(0.005429\). [Ten direct residual tests](review-session/growing/UnitChecked.json) check the second root in the defining cosine equation.

Under arbitrary simultaneous relative errors at most \(10^{-40}\), a **different** [weighted estimator](review-session/growing/alternate/Uniform.md) has [two-sided bounds](review-session/growing/alt-review/Review.md) \(7.9719\,10^{-23}<|\widehat u_1-u_1|<8.7667\,10^{-23}\) for every integer endpoint at least 153. Its fixed weights retain a small bias even on exact input.

[The two-jump proof](review-session/growing/measurement/Measurement31.lean) recovers an original root and filter value from a band with exactly one surviving pole. Its [radial inverse](review-session/growing/radial/README.md) uses the continuous height curve. With an unknown nonconstant affine filter, two surviving bands give its zero. [Lost31](review-session/growing/lost/Lost31.lean) proves the exact test for a cancellation, reconstructs the missing root and rules out the opposite point despite its identical radius. In [blind tests](review-session/growing/reverse-test/Report.md), erasing each of the first three roots separately, the largest absolute error at endpoint 320 was below \(2.438\,10^{-53}\). Both opposite-point controls failed the phase check. [Bounded analytic filters](review-session/growing/Bounded.md) are identified in a separate written proof from the entire surviving sequence.

[The rational representation test](ju/Compatibility.md) and [the second reader, §5](review-session/second-read/Review.md) show that a commuting unital rational Hamilton action and \(J^2=-23I\) require dimension divisible by eight. [The six-slot calculation](review-session/FibersCorrected.md) classifies the fixed-length readings. There are 15 quadratic generators for tags, three cubics for the vector, three quintics for the vector with tag and none for the two opposite vectors together. The independent check covered all 18,564 multisets through degree 12. [The relation test](dijk/Relations.md) explains how disconnected fibers detect new degrees.

## 3. Which earlier results did the work

| Supplier | Caller and role | Remaining assumption or scope |
|---|---|---|
| EllipseCycle and EllipseLattice | [Rows31](index/modules/Rows31.md) partitions the original finite counts and keeps endpoint equalities | No prime distribution hypothesis enters the lattice identity |
| EllipseCRT30.residue_equiv | [Sharp31](review/Sharp.md) identifies the complete-period cancellation through grid_cancel | Endpoint rounding and the diagonal count have separate arguments |
| EllipseInverse30 and the mass identity | [Joint31](index/modules/Joint31.md) specializes harmonic, cubic and deletion results to the signed coefficients | This joins the actual coefficient families |
| EllipseInverse30.signed_inverse | [ActualGao31](index/modules/ActualGao31.md) transfers the local table and exhibits two equal squarefree readings with opposite inverse signs | A singleton label by itself loses that sign |
| The two log derivative tables | [SecondProduct31](index/modules/SecondProduct31.md) and [CubeRead31](index/modules/CubeRead31.md) preserve whole products and prime powers | A restriction on the inverse divisor alone can break the regrouping |
| MellinRootPeeling.recover_each_root | [DiskSeries31](index/modules/DiskSeries31.md) controls the entire remaining stream after each fixed rank | This input is specific to the unit-coupling Mellin data |
| Mathlib mean value and meromorphic identity theorems | [CircleMean31](index/modules/CircleMean31.md), [Unique31](index/modules/Unique31.md) and [Join31](index/modules/Join31.md) transfer the calculation from local expressions to one universal sequence | Any representative agreeing as a germ gives the same averages |

The [row discovery record](rows/README.md) traces a different lead through the example at 13. That example supplies the seed of a particular family. It has no variable interval or rounding estimate. The [second reader](review-session/second-read/Review.md) checked the modulus-to-injectivity bridge, which also needs positive spacing and strict angle order. These comparisons distinguish a search result from a verified application.

## 4. Failed arguments and repairs

| Attempt | Failure and replacement |
|---|---|
| Recover rotated algebraic integers from one prime's digits | Conjugation can move that prime. Distinct lifts agreeing to arbitrary precision can disagree after rotation. The [actual construction](openai/Specialization.md) retains an integral carry and tests the original elements. |
| Determine the inverse sign from the number of large singletons | The examples \(31^2,37^2\) agree in both recorded quantities for every cutoff, with opposite signs. Keep the local square correction in §7. |
| Price a fixed number of long populations separately | The two-prime term eventually contributes at scale \(Z/\log^2 Z\). Retain the remaining even populations and the mass correction. |
| Use the determinant as the whole triangle | It omits a changing second moment at 23 and loses the class at sixth powers. [The cube calculation](review-session/Hidden.md) recovers the original weight. |
| Use the same cubic move whenever \(x-h\ge2\) | At \((aoz)^2,(bkk)^2\) distance stays at two. [Split at \(h=0\)](review-session/FibersCorrected.md) and use \(aoz\to bkk\) there. |
| Integrate a truncated Taylor series | Every circle then has the same mean. Use the continued function, or a rational approximation built from all available coefficients. |
| Assume a larger last height automatically improves a short-window ratio | [The exact cofactor](review-session/last-tag/README.md) quantifies the leverage of one late error. A radius count can also lag. The five outer fits called ten poles in disks containing 17, 15, 13, 12 and 12. [The inner estimates](review-session/growing/Selection.md) remain accurate. |

## 5. Periodic discrepancy

Let \(A(n),B(n)\) count all signed ordered solutions to \(x^2+xy+6y^2=n\) and \(2x^2+xy+3y^2=n\). Set \(a=(A-B)/2\), \(m=(A+2B)/2\). For \(X\ge1\), integral \(c>0\) and any complex \(c\)-periodic weight on the integers of modulus at most one, write \(S_h(X)=\sum_{1\le n\le X}a(n)h(n)\). The [sharp result](core/Sharp31.lean) gives
\[
 |S_h(X)|\le \sum_{r\bmod c}\left|\sum_{\substack{1\le n\le X\\ n\equiv r\bmod c}}a(n)\right|\le c\sqrt X .
\]
The unrestricted constant **one** is attained at \(c=X=1,\ h=1\). [Diagonal31](rows/diagonal/Diagonal31.lean) also gives \(c(\sqrt{24X/23}+2)/3\) and \(c\sqrt{X/K}\) for \(0<K\le5,\ X\ge K\). For lower bounds \(c\ge2,3,4,5\), the sharp constants relative to \(c\sqrt X\) are \(1/\sqrt2,1/\sqrt3,\sqrt3/4,\sqrt3/5\) by [a written reduction and exhaustive exact checks](finite/Diagonal.md). For \(\sqrt X\ge c\) the [dual argument](review/Dual.md) gives \(O(cX^{1/4}+c^{2/3}X^{1/3})\).

## 6. Squarefree ideals

Let \(b*a=\delta_1\) for Dirichlet convolution, \(q(n)=\sum_{d^2\mid n}b(d)a(n/d^2)\), \(D=\lfloor\sqrt X\rfloor\), and \(Q=|\sum_{1\le n\le X}q(n)h(n)|\). Squarefreeness here belongs to ideals. Both estimates below are [checked for the actual coefficients](joint/Joint31.lean),
\[
 Q\le c\sqrt X\sum_{d\le D}\frac{|b(d)|}{d\gcd(c,d^2)},\qquad
 Q^3\le(c\sqrt X)^3(5401/2520)^2\big(1+6\log D+\tfrac92\log^2D\big).
\]
[The cube](cube/Residual.md) gives a local convolution majorant. More generally \( |b|^{*(v+w)}\le m^{*v}*a^{*w}\) coefficientwise precisely when \(2w\le v\) for natural \(v,w\). The extremal local obstruction already appears at two.

With \(L=\log(2X)\) and \(D_c=\sum_{d\mid c}1/d\), take the better of the following **written** estimates, for each fixed \(\epsilon>0\),
\[
 Q\ll \frac{\min(X,\sqrt{cX}\log(2c)\sqrt{D_c})}{L^{1/3}},
 \qquad Q\ll_\epsilon c^{1/2+\epsilon}\sqrt X\,e^{-\kappa_\epsilon\sqrt L}.
\]
See [Dual](review/Dual.md), [Strip (B)](harmonic/Strip.md) and its [review](cube/StripReview.md). Strip (A) gives the inverse and signed logarithmic derivative only on the larger scale \(\sqrt c(1+\log c)^2 X e^{-\kappa\sqrt L}\).

## 7. Euler deletion and parity

For a finite prime set \(P\) and \(X\ge0\), the [specialized deletion bound](joint/Joint31.lean) on the absolute value of the signed sum restricted by \((n,\prod_{p\in P}p)=1\) is
\[
 c\sqrt X\prod_{p\in P}\left(1+\frac{|a(p)|}{\sqrt p\gcd(c,p)}
        +\frac{|m(p)-1|}{p\gcd(c,p^2)}\right).
\]
The quadratic term vanishes at 23. The [truncated version](delete/Endpoint.md) absorbs primes dividing the period at no cost. For all primes through \(Y\) and \(\log Y/\log\log X\to\kappa>0\) finite, its absolute auxiliary cost satisfies \(\log U/\log X\to\max(0,1/2-1/\kappa)\). The signed discrepancy can be smaller.

For \(z\ge23\) the [exact correction](gao-q/ActualGao31.lean) is \(\mathrm{flipped}_z*\mathrm{Den}_z=q*\mathrm{Num}_z\) with the local factors in that file. Count only \(p>z\) with valuation **exactly one**. At \(31^2\) and \(37^2\) both singleton counts vanish and both \(q\)'s equal one. The inverse values are \(+1,-1\). Inert squares retain the latter sign. [The folded log sign](fold-read/Sign.md) applies after completing the pairs at a fixed norm. [The complete fold](obstruction/Fold.md) preserves the derivative and subtracted integral.

## 8. The signed long factor

The target is [Long (4)–(5)](../ellipse30/Long.md) with the same long interval, smooth weight and scale. The required one-sided inequality is
\[
 2(B_0-B_1)\le C\sqrt Z\,b^{49},\qquad b^{2J+98}\le Z\le b^{2J+102}.
\]
Here \(b\) is the scale parameter. Fix the base and \(J\) in advance. The long inverse factor lies in \([Z^{1-\delta},Z]\), with a positive even number of singleton primes above \((\log Z)^2\).

* [The population calculation](obstruction/Population.md) shows that \(C_2\) is eventually positive of order \(Z/\log^2 Z\). The even tail cancels each fixed initial segment to every fixed inverse-logarithmic order. [The unitary alternative](exclusive/Fold.md) changes the coefficients and retains a truncation bias.
* [The marked estimate](review/Population.md) retains every singleton count, every small-prime valuation through \(y\le\exp(B(\log X)^{6/7})\) and the residue modulo \(c\). Against any bounded complex table of these labels the inverse sum is \(O_B(\sqrt{cD_c}X e^{-\kappa_B(\log X)^{1/7}})\).
* With the fixed switch of [Joint](long/Joint.md), \(L=\log Z,\ H\asymp L^{2q},\ h=\log H\) and \(q>1\) fixed, both recombined sign masses satisfy
\[
 \frac hL\log(V_\pm/Z)=(m-1+4/\pi)\log h+O(\log\log h).
\]
  Here \(m=1\) for the correction at 5 and \(m=2\) for the dyadic one. [JointWords §§5–7](review/JointWords.md) and the [phase review](review/PhaseCheck.md) include the rounding correction and the cited zero-free input. Only a one-sided secondary coefficient follows. [The tapered switch](long/JointTaper.md) produces different coefficients.

Taken together these results explain the loss from separating signs. The uniform signed power bound remains unresolved. [The receiver](long/Receiver.md) gives sufficient averaged variants. [The boundary analysis](review-session/holistic/Boundary.md) specifies which poles the untilted reading detects.

## 9. Dependency checks and compiler evidence

The closing snapshot contains **41 complete selected audits**. [The missing-root theorem](matrix/missing-signal-audit.json) reaches 59,470 dependencies, [the site criterion](matrix/missing-site-audit.json) 31,867 and [the opposite-point control](matrix/missing-twin-audit.json) 31,804. All three have zero missing entries. Six other ellipse declarations have successful shared Lean checks but incomplete full audits due to memory limits. Their exact names and pending steps are in the status file. No independence claim is made from those incomplete graph paths.

The [machine-readable status](matrix/Status31.json) records the selected full audits, exact revisions, required paths, hashes, exclusions and pending names. [Status31.py](matrix/Status31.py) reads the local receipts. The completed entries have zero missing dependencies, complete graphs and passing axiom policies. The [twelve excluded names](review/SharpDry.json) include the aggregate, window, arithmetic, strict signed, later zero-location and tensor conclusions. An exact-name check alone cannot exclude every conceivable restatement. Read the hypothesis and definition paths along with the algebra.

* [The sharp graph](review/SharpFull.json) reaches 16,790 names. The existing CRT supplier enters through the grid cancellation. [The original evidence](review/Sharp.md) distinguishes the theorem, reuse and bounty.
* [The declaration of a continuation](matrix/circle-joined-audit.json) reaches 59,400 dependencies and [one increasing sequence](matrix/circle-sequence-audit.json) reaches 59,382. [The independent traversal](review-session/growing/graph-check/Joined.log) confirms the selected paths. [The earlier review](review-session/growing/graph-check/Review.md) explains why one needs overlap and germ agreement as well as a mean calculation.
* [The unlabelled recovery](matrix/measurement-single-audit.json) reaches 59,449 names. [The affine calibration theorem](matrix/measurement-affine-audit.json) reaches 59,456. [Seven independent traversals](review-session/growing/graph-check/Calibration.log) checked 28 required paths and separated the estimator definitions from the indexed list used to prove correctness. The definitions depend on a real inverse by classical choice. [The missing-root module](index/modules/Lost31.md) has seven standard axiom reports.
* The first [Joint31 input review](matrix/JointInputs.md) identified two unregistered paths. The [corrected input list](matrix/JointInputs.json) supplied the subsequent successful [consumer check](index/modules/Joint31.md). The current dashboard supersedes the earlier workflow snapshot. [Rows31](rows/README.md) measured a peak of 955.75 MiB resident and 3,213.12 MiB private commit. The shared compiler admission rules and graph admission rules are separate.
* The graph count covers selected declarations. The [verification index](index/README.md) covers source and capture evidence for the broader set. None of these graph traversals is a fresh rebuild of the entire shared Mathlib dependency tree. Proposals remain subject to owner review.

## 10. Engine scoreboard

**32 points awarded** across 26 bounty points, three milestone points and three reuse points. Each row links to the corresponding engine receipt. Reuse rows name the actual declaration used.

| Recipient | Award | Points |
|---|---|---:|
| carl-ellipse31 | [Sharp periodic residue discrepancy](review/SharpReceipt.json) | 8 |
| carl-inverse30 | [Existing inverse certificate](matrix/inverse-award.json) | 5 |
| ellipse31-harmonic | [Cubic harmonic transfer](matrix/box-award.json) | 3 |
| ellipse31-interval | [Principal filter](matrix/principal-award.json) | 5 |
| ellipse31-cube | [Coefficient convolution cube](matrix/cube-award.json) | 5 |
| ellipse31-rows | [Uniform diagonal milestone](matrix/diagonal-milestone.json) | 1 |
| ellipse31-crt | [Mass identity milestone](matrix/mass-milestone.json) | 1 |
| ellipse31-gao | [Singleton obstruction milestone](matrix/actual-gao-milestone.json) | 1 |
| ellipse-crt | [Use of EllipseCRT30.residue_equiv](review/SharpApply.json) | 1 |
| ellipse31-harmonic | [Use of E31.Box.ones_val](matrix/mass-applied.json) | 1 |
| carl-inverse30 | [Use of EllipseInverse30.signed_inverse](matrix/actual-gao-applied.json) | 1 |

[The deletion audit](matrix/delete-full.json) reaches 9,811 names. [The producer proposal](matrix/delete-proposed.json) identifies the intended copy for [owner review](matrix/delete-applied.json). No additional points are included for proposals or pending reviews.

## 11. Questions in descending order of mathematical value

1. Can the unrestricted complete-product cancellation be retained in the one-sided long sum when its mask is a function of \(d\) alone? Test the mass derivative and the integral correction together. Keep the original fixed scale and the entire shell.
2. Can the signed \(V_+-V_-\) be estimated before bounding the two large sign masses? [The mode analysis](long/JointModes.md) gives the precise comparison. A fixed taper changes the object, so use its own transfer identity.
3. Can one bound the small identity component in [the split mixture](tools/Range.md) jointly with the turn component? This would retain common zeros and specify the actual calendar of admissible scales.
4. Under specified bounds for the filter and background, can finite observations certify the number of poles in a band and a positive gap from the phase impostor? [Selection](review-session/growing/Selection.md) and [the finite erasure controls](review-session/growing/reverse-test/Report.md) supply tests. The exact analytic result and the separate interval estimates have different hypotheses.
5. Can the inverse estimate with simultaneous singleton, small-prime and residue labels reach a power saving on the full long interval? Compare the exact square correction and [the balanced expansion](review/Balanced.md).

## 12. DOTS and future work

[DOTS.md](DOTS.md) gives the normalizations, direct links, failure cases and first targets. [Ledger.md](Ledger.md) records the shared interface. For the latest experiment read [Recovery](review-session/growing/Recovery.md), then [the independent checks](review-session/growing/graph-check/Calibration.log) and the [blind reconstruction](review-session/growing/reverse-test/Report.md). Preserve the separation between data generation, estimation and scoring.

For a new formal step use the [workspace rules](../../AGENTS.md) and [project guide](../lean-research-engine/Projects.md). Reuse the listed loaded pins and shared checker. Revalidate the source and graph hashes before reusing an audit. The index can be regenerated locally with the workspace Python and verified with the same command plus the check flag. The analytic tests use the recorded python-flint versions in their own directories. All work here remains local and private.
