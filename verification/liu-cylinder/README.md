# Liu, the cylinder and the grid

**What happens when we paint first?** [The ring, the prime sum and the height test](Depth.md) shows how to recover the split mass from a translated length and how to read the old degree-24 over degree-eight ratio with its original constant. The same numerical height can label an entire parameter sphere under a fixed reference. The archived 640-step returns are planar throughout the witness interval.

**Quaternion fixed pairs.** [Open the rotatable Dottie spire](experiments/dottie-spire.html) or [read the derivation](Spire.md). The Hamilton extension has a circle of fixed pairs at the Dottie setting. One complex step at the projected pair recovers the radius. Applying the cylinder's square-zero mark to both slots before projection also recovers the direction.

This research directory started from project revision `3e1800be925e99decb6138bd1efc919ddfeb9f48`. The released proof and its imports are unchanged. For the actual degree-24 field the input can be read from three quaternion sums. For every finite Galois field it can be written as one prime inequality, as the cost of two integer axes, or through a single signed reading selected by polynomial divisibility. The simultaneous upper estimate remains open in this route.

**Start here.** [Inspect the matrices interactively](Matrices.html) or [follow the calculation on the actual fields](Cylinder.md). [The two geometric arguments](Geometry.md) and [the dependency table for all 73 modules](Modules.md) explain what the changes remove and retain. [The Gaussian review](GaussianReview.md) covers the separate spectral proposals and [interval results](GaussianIntervals.txt).

## What the additional measurements give

- [One signed channel](LiuRingCylinder.lean) and [one translated squared length](LiuRingAnchor.lean) each give an equivalent prime test. The [untranslated loss](LiuRingLoss.lean) works for degree at least three with one order comparison. [The shell calculation](LiuRingShell.lean) checks the earlier ratio and area implication directly.
- [The quadratic field](LiuAverageHeight.lean) now has a signed exponential bound for every fixed positive multiple of the squared width at sufficiently small widths. [The painted version](LiuRingRates.lean) retains this rate. [The contour test](LiuDottieDepth.lean) separates the height and depth inequalities from the analytic continuation hypothesis.

- [Parity](LiuParity.lean) recovers signed prime paint at a jump. [The paired checksum](LiuChecksum.lean) only sees the exceptional prime 2 in the doubled comparison. [Nested paint](LiuPaint.lean) retains recorded axes through weighted sums.
- [The polynomial mask](LiuMask.lean) selects all late split primes with one integer across the shifts. [Tagged edges](LiuTagged.lean) keep signed entering contributions. [The oriented determinant](LiuOriented.lean) simultaneously reads the product of both axes and the second axis. [The quarter-line mark](LiuQuarter.lean) retains the sign of a squared coordinate. [The rotor](LiuRotor.lean) distinguishes all twelve marked powers.
- [Unwrapped phase](LiuAveragePhase.lean) gives the central binomial coefficient. [Averaging](LiuAverage.lean) controls the finite-row error. [The fixed polynomial version](LiuPolynomialAverage.lean) keeps every allowed starting position. [The joint theorem](LiuJoint.lean) checks the marked height and gives the equivalence with the target statement. Its input remains a simultaneous upper bound.
- [The factorial bound](LiuAverageGaussian.lean) controls the total prime mass. [The exponential improvement](LiuAverageDecay.lean) gives a uniform error of order $C e^{-c\delta^2 T}$ for that total, with $c>0$. Its proved exponent is smaller than the required one. [The combined field series](LiuAverageField.lean) supplies the target under a continuation hypothesis. For every finite Galois field and arbitrarily small positive $\delta$, the regularized series on the right edge must extend differentiably over the [rectangle](LiuAverageRectangle.lean) with real bounds $-(1/2-5\delta/2),\delta$ and imaginary bounds $\pm 10^6/\delta$. This continuation is open.

The dynamical parameter of the Dottie fold and the arithmetic normalization called `dottieHeight` play distinct roles. The quaternion calculations concern retention of information. They do not establish the required upper bound.

## The exact target

Fix $K/\mathbb Q$ finite Galois of degree $n$. Write $\theta=\sqrt2/4$. For arbitrarily small positive $\delta$ there must be a real $C$ and arbitrarily large positive $T$ such that **every** integer $0\le i\le \delta T^2$ satisfies the following estimate. Define

$$
x_p=\log p-(T-i/T),\qquad v=\delta^2T/10^{12},\qquad
S=\{p: |x_p|\le\delta T/20000\},
$$
$$
w_p=\frac{p-1}{p^2}\frac{e^{-x_p^2/(2v)}}{\sqrt{2\pi v}},\quad
a_p=w_p\log p,\quad A=\sum_{p\in S}a_p,\quad
S_K=\sum_{\substack{p\in S\\p\ \mathrm{splits\ completely\ in}\ K}}a_p.
$$

The entire input is

$$
\boxed{D_K=(A-1)-\theta(S_K-1/n)\le C E,\qquad E=e^{(-1/2+3\delta)T}.}
$$

Here $C$ can depend on $K,\delta$. One $T$ must work for all those shifts. With $N=A-S_K$ the same statistic is $(1-\theta)(A-1)+\theta(N-(1-1/n))$. A failure forces an excess of total or nonsplit mass at that shift. The disjunction need not choose the same side across different shifts. [LiuDifference](LiuDifference.lean) checks the algebra and equivalence with the normalized [Mathlib input](LiuPrime.lean). The latter retains the rational weight at ramified primes.

**Scope.** The split multiplier is inspired by Liu's long Theorem 12.3. The Gaussian, normalization, window and mesh belong to this specialization. Liu's own kernel, fourth powers, treatment of ramification and proof of the prime estimate differ. [LiuCylinder.field_iff](LiuCylinder.lean) identifies the input for $K$ with the conjunction of the two RH statements for $K$ and $\mathbb Q$. The all-field version is equivalent to the repository's ERH statement and its finite-grid line. This is a conditional reduction. Calling [CompareRoutes.old_proof_supplies_bound](CompareRoutes.lean) would bring the original tensor proof back through the field conclusion.

## How much of the old matrix construction works?

1. **Reading the prime.** [LiuMarks](LiuMarks.lean) reuses `CylinderWire.pair`, `ClassReadout.recover` and the old arithmetic comparison. Above 23, the identity slot of the actual cylinder agrees with complete splitting in the degree-24 field. [LiuReturn](LiuReturn.lean) checks frame transport, the old dyadic coefficient, the missing degree-eight term and equivalence of the two readers. [The calculation](Cylinder.md) explains why the relative projection alone loses that term.
2. **Keeping both sides.** [LiuAxes](LiuAxes.lean) applies the original [oriented table](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/source/OrientedPrimeTable.lean) and [integral lift](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/source/OrientedLift.lean) to the split tag. [LiuWindows](LiuWindows.lean) checks the exact quantifiers and proves that the late windows avoid the small primes. This works without a 24-element group assumption.
3. **Keeping the diagonal.** [LiuTriangles](LiuTriangles.lean) and [LiuOpposite](LiuOpposite.lean) give the two rank-16 translation matrices, their equal squares and their distinct rank-eight signed projections. [LiuDiagonal](LiuDiagonal.lean) checks full rank for the translated one-weight test on any nonempty finite group. [LiuBalanced](LiuBalanced.lean) supplies the character filter and prime-power identities in the second note. Its local bad-prime checks use the stated inertia model.
4. **Testing positive area.** [LiuFrequency](LiuFrequency.lean) links the frequency inequality to the project's closed cells. A sign chosen from the observed signal attains the upper bound. A single predetermined frequency gives only a lower certificate for area. [GaussianReview](GaussianReview.md) treats a different matrix, using sums over zeros at positive times.
5. **Gaussian matrices.** [LiuMoments](LiuMoments.lean) proves the forward implication for any convergent positive sum of critical-line Gaussians, the paired matrix inequality in both directions, and the two-grid test on individual exponents. The [written interpolation argument](GaussianReview.md) explains how to pass from positive matrices at unbounded sizes to the individual tests. The [finite checks](GaussianIntervals.txt) cover sizes one to five on both grids. The proof of the interpolation step and the completed explicit formula are outside Lean.

### The integer hypothesis, with one rounding precision

Let $S_+$ denote the completely split primes in $S$ and $S_-$ the others. Put
$$
B=(1-\theta)\sum_{p\in S_+}\log p+\sum_{p\in S_-}\log p,\quad
m=\lceil B/E\rceil+1,\quad b_p=\lfloor m w_p\rfloor.
$$
Seek integers $x,y$ with $x^2\ne y^2$ such that
$$
p^{b_p}\mid x-y\ \ (p\in S_+),\qquad
p^{b_p}\mid x+y\ \ (p\in S_-),
$$
$$
\boxed{(1-\theta)\log |x-y|+\log |x+y|
       \le m(1-\theta/n+CE).}
$$
The original symmetric matrix already attains the minimum. If $P_\pm=\prod_{p\in S_\pm}p^{b_p}$, use $x=(P_++P_-)/2,\ y=(P_--P_+)/2$. All primes in these late windows are odd. Any other admissible nonzero forms are integer multiples of the same products. The remaining issue is the **size of the minimum across the required windows**. Changing orientation alone cannot shrink it. Rounding costs at most $B/m\le E$. The forward implication keeps $C$ and the reverse uses $C+1$. The proof requires one precision per window, common to the two axes.

This is where the two matrix questions differ. Our finite reading is reversible. [The original four-table obstruction](TensorRoute.md) bounds the cost of approximating many simultaneous crossing tests with both modular and real errors. The two-axis statement reaches the field conclusion conditionally. There is no proved converse to the four-table obstruction here.

## How the sign and Dottie height enter

**Real zeros.** In [OpenAI's residue calculation](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1805-L1831), the class functions are normalized per element. Multiplying by class size and summing counts each Frobenius power once. The resulting residue is $-\mathrm{ord}\zeta_{\mathbb Q}$. For real $1/2<x<1$ the rational order is zero. The identity residue is $-m_K/n$, leaving $m_K/n$ in the complement. [The selection argument](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1942-L1983) can pick a positive class. [LiuCancellation](LiuCancellation.lean) uses `OrbitAnalyticTurn.fixed` over $\mathbb Q$ and the cylinder's [dyadic sign argument](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/verification/cylinder-channels/comparison/source/DyadicSign.lean). Its statement for class-indexed residues assumes those class functions represent the indicated prime series. Its aggregate and nonidentity-layer statements do not require separate class continuations.

**One fixed weight.** The normalized residue in [LiuOneWeight](LiuOneWeight.lean) is
$$
\frac{\theta\,\mathrm{ord}\zeta_K/n-\mathrm{ord}\zeta_{\mathbb Q}}
{2(1-\theta/n)}.
$$
The denominator is positive. Integer orders and irrational $\theta$ preclude hiding a nonzero upper order by cancellation with the rational term. [LiuLayer](LiuLayer.lean) also preserves an alternative reduction by averaging over a relative layer.

**Nonreal zeros.** In the Gaussian formula the phase is $(z-1)(T-u)+cT(z-1)^2/2$. Shifting $u$ by $d$ changes its imaginary part by $-d\,\Im z$. For $h=|\Im z|>0$ the [inverse flank formula](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/lean-ideal73/DottieHeightTransport.lean) and [marked-arrow theorem](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3e1800be925e99decb6138bd1efc919ddfeb9f48/lean-ideal73/DottieMarkedHeight.lean) give a positive $x$ at $y=1$ and
$$
\Delta=\log\big(\|(x,y)\|^{320}/y^{320}\big),\qquad h\Delta=2\pi.
$$
[LiuPhase](LiuPhase.lean) chooses a maximum of the cosine within one turn and guarantees a following interval of length $(1-\kappa)/h$ where it is at least $\kappa$. [LiuGaussian.vanish](LiuGaussian.lean) uses that proof at $\kappa=1/2$, with a mesh of spacing $1/T$ and the existing contour and dominance results. The kernel graph actually follows `vanish → LiuDottie.widths → calibrated → dottieFlankHeight_inverse` and the marked-arrow formula. This uses the analytic inverse coordinate. It makes no assertion about periodic orbits at arbitrary heights.

**Super Zeta.** [LiuGrid.zeros](LiuGrid.lean) identifies a zero of the finite-grid reconstruction at $s$ in the positive half-plane with a zero of the continued function at $w=2s$. Thus $\Re w=1/2$ corresponds to $\Re s=1/4$. [LiuDottie](LiuDottie.lean) checks the half-turn for the marked ordinate and its error at the next allowed mesh point, at most $h/T$ when there is room. At the archived disk centre $\Im w=h-1/512$, a full marked turn leaves a correction $+\Delta/512$. The spectral ordinate, log-prime scale and integer height are three distinct quantities.

## Page guide and provenance

| Supplied pages | Reading |
|---|---|
| Short 1–15 and long 1–29 | [Frobenius correlations, interval test and dependencies](Frobenius.md) |
| Long 30–99 | [§§9–30, residue tests, local matrices and the degree-24 tower](Applications-I.md) |
| Long 99–221 | [§§31–39, signed characters, numerical tests and phase arguments](Applications-II.md) |
| Long 221–261 | [§40 and Appendices A–D, two-cut calculation and bibliography](Supplements.md) |

[Pages.csv](Pages.csv) indexes all 276 physical pages, including the references. The supplied printouts are Hexagon 2612.02752v1 (15 pages) and 2612.02665v2 (261 pages). The survey used page renders and aligned searchable text from [the short edition](https://hexagonmath.org/pdf/2612.02752v1) and [long v1](https://hexagonmath.org/pdf/2612.02665v1). Long v2 pp. 15–257 generally align with v1 pp. 14–256. We checked changed front matter, p. 21, end matter and selected formulas directly against the supplied edition. The alignment score is a layout check. The survey does not certify identical text across versions, every numerical certificate or the validity of every proof.

The short proof uses OpenAI's [volume inequality](https://github.com/openai/math/blob/main/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L12103-L12141) and carry estimates. It does not call our `matrix_obstruction` or `control_of_matrix`. [Geometry.md](Geometry.md) compares their different quantifiers. A shared admissible law can imply corresponding separate bounds under matching hypotheses. The volume inequality and the four-table obstruction have different objects and conditions. Their logical ordering would require an additional reduction.

## Local verification

The [Lean 4.37 replay](replay-437/README.md) covers the fourteen historical Liu entry files and compares the two proof graphs. The bound in `LiuCylinder.conclusion` is a hypothesis. See the [independent cylinder audit](independence/README.md) for the newer arithmetic work.

The original pinned project uses Lean 4.35.0. [Local kernel replay](Replay.txt) checked 80 modules with 1,462 declarations, including five project support modules. Two quadratic field files replayed first because older upstream modules import them. The other 78 replayed together. The comparison with the old proof ran separately. [closure.json](closure.json) separates loaded modules from declarations reachable in types and proof terms. The [first audit](LiuAudit.lean) starts at `LiuCylinder.conclusion`. The second runs the same traversal at `LiuWindows.criterion`. Both contain the Dottie and finite-grid steps. The second also contains `LiuAxes.exact_height`, `le_of_fits` and `CylinderDet.det_oriented`. The [module map](Modules.md) gives actual call paths for the first root. An auxiliary comparison file deliberately imports the historical proof. It is separate from both roots.

| Root | OpenAI used | OpenAI imported | Tensor used / imported |
|---|---:|---:|---:|
| Old supplied field conclusion | 761 | 798 | 95 / 98 |
| Conditional prime-to-grid implication | 73 | 87 | 0 / 0 |
| Integer-matrix equivalence | 73 | 87 | 0 / 0 |

The first and second new roots use the same OpenAI modules. `Tensor` here is `OAI.NumberTheory.Transcendence.Tensor`. The checks also exclude `TensorRate`, `Price`, `SpectralPrice` and `Activation`. [CompareRoutes](CompareRoutes.lean) checks the same functions by definitional equality and shows how the original obstruction implies the new input via the old result.

Use [check.py](check.py) with `--path-file` pointing to a prepared project `LEAN_PATH`, optionally `--compare`. It compiles in a temporary directory. [ReplayLiu](ReplayLiu.lean) replays the new research modules together against compiled upstream imports, checking their actual object paths and excluding a prior import of any replayed module. `--replay` selects the stock per-module driver instead. `--graph` and `--matrix-graph` read existing graphs without rebuilding. Local results used separate compiler calls, kernel replay and the graph-only report. The original graph is the saved project audit. Upstream Lean dependencies were reused. No clean rebuild of the whole repository or hosted CI is asserted.
