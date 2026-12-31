# Discriminant −23 research handoff

Start with [the two ellipses and six embeddings](review-session/Reply.md), read with [the corrections at 23 and on orientation](review-session/holistic/Review.md). Then open [the prime weights](openai/Specialization.md) and [the signed target, equation (5)](../ellipse30/Long.md). The local counts agree. The missing step on this route is a uniform **one-sided arithmetic estimate** after restoring the signs and the mass correction.

## The target to preserve

Let \(A,B\) count all ordered signed integer representations at positive norm n by \(x^2+xy+6y^2\) and \(2x^2+xy+3y^2\). Put
\[
 a_0=m=(A+2B)/2,\quad a_1=a=(A-B)/2,\quad
 \mu_i*a_i=\delta_1,\quad \Lambda_i=\mu_i*(a_i\log).
\]
Here \(*\) denotes Dirichlet convolution. Lean uses false for mass and true for signed. With \(W(x)=\rho(-\log x)/x\) for a fixed smooth probability density compactly supported in \((0,c)\), the centered reading is
\[
 T_0(Z)-T_1(Z)=\sum_n(\Lambda_0-\Lambda_1)(n)W(n/Z)-Z.
\]
At \(p^j\) the difference is \(3\log p\) precisely for a turn with \(3\nmid j\), and zero otherwise. Both complete logarithmic rows vanish at products of distinct prime bases. See the [local table](../ellipse-inverse30/README.md), [ideal proof](mass/ideals/Ideals.md), [mass convolution](mass/README.md) and [finite comparison](obstruction/Match.json).

[Long (4)–(5)](../ellipse30/Long.md) retains \(Z^{1-\delta}\le d\le Z\) with a positive even number of primes \(p>(\log Z)^2\) occurring **exactly once** in d. For these sums \(B_i\) the sufficient test is
\[
 2(B_0-B_1)\le C\sqrt Z\,b^{49},
 \qquad b^{2J+98}\le Z\le b^{2J+102}.
\]
Fix the base and J before b grows. The bump, truncation and constant must work throughout the shell at every sufficiently large admissible scale. The scale papers use m for \(b^J\). [Receiver](long/Receiver.md) gives weaker sufficient averaged tests. [Window routes](Window.md) lists consumers and their remaining inputs.

## Periodic sums and squarefree ideals

Take \(X\ge1\), any integer \(c>0\) and any complex c-periodic h of modulus at most one.

* **Checked Lean.** [Sharp31](core/Sharp31.lean#L1593) proves \(|\sum_{n\le X}a(n)h(n)|\le c\sqrt X\), with equality for \(c=X=1,\ h=1\). Its residue theorem takes absolute values after summing within each residue. See the [source audit](review/Sharp.md), [row proof](../digest31-review/Review.md) and [module evidence](index/modules/Sharp31.md).
* **Checked Lean.** For \(q(n)=\sum_{d^2\mid n}\mu_1(d)a(n/d^2)\), [Joint31](index/modules/Joint31.md) bounds the periodic sum by \(c\sqrt X\sum_{d\le\sqrt X}|\mu_1(d)|/(d\gcd(c,d^2))\) and gives a closed cubic bound. See [the pinned input audit](matrix/JointInputs.md). A squarefree ideal may have nonsquarefree integer norm.
* **Written refinements.** Put \(L=\log(2X)\), \(D_c=\sum_{d\mid c}1/d\). [Dual (1)–(2)](review/Dual.md) bounds the ordinary signed sum by \(O(c X^{1/4}+c^{2/3}X^{1/3})\) for \(\sqrt X\ge c\). For the squarefree sum use the better of
\[
 \frac{\min(X,\sqrt{cX}\log(2c)\sqrt{D_c})}{L^{1/3}},
 \qquad c^{1/2+\epsilon}\sqrt X\,e^{-\kappa_\epsilon\sqrt L}
\]
up to implicit constants. The second is [Strip (B)](harmonic/Strip.md), reviewed in [StripReview](cube/StripReview.md). Its (A) controls the periodic inverse and signed prime powers only on the larger scale \(\sqrt c(1+\log c)^2 X e^{-\kappa\sqrt L}\). [Balanced](review/Balanced.md) gives a separate expansion. [Deletion](delete/Endpoint.md) and [arbitrary moduli](delete/AllModuli.md) price additional coprimality.

## What signs survive

* [Fold31](fold/README.md) and [the sign calculation](fold-read/Sign.md) give sign \((-1)^k\), allowing zero, at fixed whole norm for each **complete** logarithmic population with k singletons. The mass kernel also has a derivative and a subtracted integral. Restore these terms in [the full fold](obstruction/Fold.md) before comparing to the target.
* [Population](obstruction/Population.md), [FixedK](long/FixedK.md) and [the independent moment sign](harmonic/MomentSign.md) explain why estimating the two-prime term alone loses a power. Its cancellation with higher even terms to every fixed logarithmic order still falls short of (5). [The unitary alternative](exclusive/Fold.md) has odd populations with sine coefficients and a nonvanishing fixed-truncation bias. [Sine review](review/Sine.md) checks the diagonal and constants. [Principal products](long/Squarefree.md) restricts outer support while retaining a signed inner kernel.
* [JointIndex](long/JointIndex.md) maps the short tables. For the fixed switch use the later [§§5–7](review/JointWords.md) and [phase audit](review/PhaseCheck.md), including the rounding correction. With \(L=\log Z,\ H\asymp L^{2q},\ h=\log H,\ q>1\), each recombined sign mass satisfies \((h/L)\log(V_\pm/Z)=(m-1+4/\pi)\log h+O(\log\log h)\), where m is the correction order 1 or 2. The secondary lower coefficient is one-sided. This written proof uses the cited fixed-modulus zero-free region. [Averaging before inversion](long/JointTaper.md) changes the coefficients. [JointSplit](long/JointSplit.md) bounds that different calculation.

## Cylinder and boundary tests

The splitting field of \(t^3-t-1\) is the cubic Hilbert class field over \(\mathbb Q(\sqrt{-23})\). For \(p>23\) the identity, one specified turn and one specified swap have weights \(A/4,\ B/4,\ (1-A/4-B/2)/3\) before multiplication by \((p-1)\log p/p^2\). [Cyclic](openai/Cyclic.md) explains why the [paper, §3](openai/Paper.pdf#page=20) chooses identity for a nonreal maximizer. The turn can miss equal-order zeros. [Specialization](openai/Specialization.md), [Lean paths](openai/LeanPaths.md) and [pin checks](review-session/holistic/Check.json) separate the class identity from activation, carry and extraction inputs.

* [Quaternion](tools/Quaternion.md), [area matching](tools/area-match/README.md) and [power recovery](tools/area-powers/README.md) connect the negative determinant to the squared first logarithmic moment. Divide its square root at \(p^j\) by **\(\log p\)**. At 23 the determinant stays constant while the second moment changes. [Sixth-power memory](tools/area-memory/README.md), [cube closure](tools/area-closure/README.md), [second products](tools/area-product/README.md) and [independent exceptions](review-session/unexpected/Review.md) distinguish what each moment retains.
* [Dottie oscillation](tools/Dottie.md), [positive averages](tools/DottieAverage.md) and [split mixture](tools/Range.md) address different questions. A scale selected within an interval need not be an assigned regular scale. [Transfer](tools/Transfer.md) requires arbitrarily narrow fixed tests or a test missing no relevant pole. The Dottie mixture detects common zeros that disappear in the original turn difference.
* [Boundary](review-session/holistic/Boundary.md) and [its referee check](review-session/BoundaryReview.md) give a dichotomy for fixed J and every fixed positive width. In the absence of zeros with unequal orders to the right of \(1/2\) in the strip, the positive excess has order \(b^{-J-49}\). A finite normalized limsup at even one width forces that hypothesis. The unconditional upper estimate remains open here.
* [Compact evaluation](tools/Compact.md) gives real theta quadrature and a counterexample to a hard \(C\log Z\) cutoff for one fixed compact test. Fast evaluation gives no size estimate for the centered value.

## Super Zeta and verification

[The final two-circle calculation](review-session/growing/Recovery.md) recovers both the root and the gain from any band containing exactly one surviving pole. [The lost-pole proof](review-session/growing/lost/Lost31.lean) recovers a cancelled root from two such bands under a nonconstant affine filter. Its phase check rejects the opposite point with the same radius. [The bounded-filter argument](review-session/growing/Bounded.md) is a separate written extension. For the six-slot relation calculation use [the repaired induction](review-session/FibersCorrected.md).

[Projection](tools/Super.md) distinguishes rotating a whole product from rotating its summands. Its signed average restores precision with an explicit coefficient cost. For fixed-index recovery start with [the integer grid](../hex-final31/Report.md), [independent second read](review-session/second-read/Review.md), [direct quadrature](review-session/quadrature/Report.md) and [precision review](review-session/recheck/Referee.md). [Last-tag sensitivity](review-session/last-tag/README.md) and [gain and drift](review-session/gain/README.md) distinguish isolated observation errors from a common scaling.

For [the growing Super Zeta cylinder](review-session/growing/Cylinder.md), hold the origin fixed and expand the radius. The [exact circle means](review-session/growing/mean/Cumulative31.lean) and [shared perturbation formula](review-session/growing/mean/Observed31.lean) apply on consecutive admissible circles. The [numerical fitter](review-session/growing/Prefix.md) uses the complete prefix from zero. Its residual error analysis needs the specified radius, degree and error model.

For changing counts and pins use the [verification index](index/README.md), [log inventory](index/Logs.md), [engine goal snapshot](matrix/CurrentCheck.json), [engine project guide](../lean-research-engine/Projects.md) and [current workflow](../lean-research-engine/Workflow.md). Follow [workspace instructions](../../AGENTS.md) and [local coordination](Ledger.md). Match the precise source hash, imports, hypotheses and printed axiom report. The local index excludes the external OpenAI pin. A finite comparison, written proof, checked declaration and full dependency audit answer different questions.
