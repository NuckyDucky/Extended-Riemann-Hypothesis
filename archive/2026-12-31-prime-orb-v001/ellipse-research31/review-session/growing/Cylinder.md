# Growing the Super Zeta cylinder from height zero

For this unit-coupling Mellin transform, the average on one circle minus the average on a larger circle gives **one root amplitude exactly**, provided the expanding disk gains one pole. Inverting the square of that amplitude recovers the complex root, with no logarithm branch choice. The second root enters at radius \(0.441216321350\ldots\). Circles of radii \(2/5\) and \(1/2\) isolate it.

The [joined Lean theorem](join/Join31.lean) gives a stronger statement. One strictly increasing sequence \(0<R_0<R_1<\cdots\to 1\) works simultaneously for all indices and every meromorphic continuation of the measured series. Taking the two means on that same function gives
\[
 \boxed{\displaystyle u_j=\big(M(R_j)-M(R_{j+1})\big)^{-2}\quad(j\ge0).}
\]
The [integral calculation](Rays.py) evaluates the original analytic kernel. The [measurement calculation](Causal.py) fits a rational function using every height from zero through a changing upper limit. The [radius search](Selection.md) uses measured coefficients alone. The numerical error bounds from these different inputs are recorded separately below.

## Unknown calibration and an erased root

[The two-jump method](Recovery.md) extends this result when a fixed analytic filter changes the amplitude. Take the same difference once more after multiplying the observed function by the circle coordinate. The ratio locates a surviving pole, whose radius identifies the original root. For an unknown nonconstant affine filter, two distinct survivors suffice to locate its zero and recover a cancelled root if the zero lies at a genuine site. The [finite tests](reverse-test/Checked.json) include two false candidates with the right radius and the wrong phase.

## Which cylinder grows

In [the nesting argument](../../../grand-rh-publish/docs/preprints/2026-12-26/PrimeCylinder.tex#L1014), two segments share their seam. The second inherits the first segment's terminal value. Squaring separately and restarting at zero loses the cross term \(2\Re(\bar v h)\). In [the disk test](../../../grand-rh-publish/docs/preprints/2026-12-26/PrimeCylinder.tex#L449) an expanding prefix keeps all earlier coefficients at the chosen radius. And [root_window_stability](../../../grand-rh-publish/lean/SuperZeta/MellinCylinderShell.lean#L47) controls a prime score uniformly in the later endpoint once its starting cutoff is fixed. The latter assumes recovered phases.

Here the samples are \(F(k)=\operatorname{entireCorrection}(1,1/4+ik)\) for integer \(k\ge0\). Their generating function is
\[
 G(q)=\sum_{k\ge0} F(k) q^k
\]
initially near zero. The geometric coordinate is \(q=\exp(-\pi+2v+2ix)\), with \(x\) taken modulo \(\pi\). The height \(v\) of the log cylinder starts at zero, and \(0\le v\le(\pi+\log\rho)/2\) expands as \(\rho\) increases from \(e^{-\pi}\) to 1. The inner disk is free of these poles. The integer \(k\) labels a Fourier coefficient on this cylinder. The numerical approximation also grows in \(k\), retaining the complete prefix. This is a new application of the nesting principle to a different function. Both endpoints of the existing [dense prime shell](../../../grand-rh-publish/verification/cylinder-channels/comparison/source/OrbitDenseRates.lean#L171) move.

## The quantity accumulated

Let \(u_j\) be the upper first-quadrant quartet roots of \(\cos^2u=u^2\), ordered as in the Super Zeta library and indexed from zero. Set
\[
 c_j=u_j^{-1/2},\quad z_j=e^{-2i\operatorname{Log}u_j},\quad
 q_j=1/z_j,\qquad \rho_j=|q_j|=e^{-2\arg u_j}.
\]
The principal logarithm fixes the mode. The strict decrease of the arguments gives \(0<\rho_0<\rho_1<\cdots\uparrow1\). For any fixed \(r\), the [previous peeling result](../../../grand-rh-publish/lean/SuperZeta/MellinRootPeeling.lean#L373) gives
\[
 R_r(k)=F(k)-\sum_{j<r} c_jz_j^k,\qquad
 R_r(k)/(c_rz_r^k)\longrightarrow1 .
\]
Thus
\[
 G_r(q)=\sum_{j<r}\frac{c_j}{1-qz_j}+\sum_{k\ge0}R_r(k)q^k,\qquad |q|<\rho_r .
\]
The second series converges absolutely on every smaller disk. Successive expressions agree in their common domain by the geometric series. This gives a single meromorphic continuation of the original germ. Each \(q_j\) is a genuine simple pole with residue \(-q_jc_j\). In [DiskSeries31](mean/DiskSeries31.lean) the exact overlap is called `G_step`, and `G_origin` identifies the original sequence. The expressions use the roots inside the proof. They do not by themselves prescribe a finite numerical continuation from unknown roots.

Write
\[
 M(\rho)=\frac1{2\pi}\int_0^{2\pi}G(\rho e^{it})\,dt,\qquad
 D(\rho)=F(0)-M(\rho).
\]
On a circle containing exactly \(r\) poles strictly inside and none on its boundary, the \(r\) displayed rational terms have average zero. This follows by expanding each in strictly negative Fourier powers. The analytic remainder has average \(R_r(0)\). Consequently
\[
 \boxed{D(\rho)=\sum_{\rho_j<\rho}c_j},\qquad
 \boxed{u_r=\big(M(\rho)-M(\sigma)\big)^{-2}}
\]
when \(\rho<\rho_r<\sigma\) and no other pole radius is between them. In particular \(F(0)\) belongs in each cumulative value and cancels in a difference. The exact single jump is the reason the principal phase need never be unwrapped. With several new poles the jump is their amplitude sum. A radius through a pole is excluded.

The original data determine the meromorphic continuation uniquely, up to irrelevant point values at isolated exceptional points. Replacing \(G\) by its Taylor polynomial before integrating would give the same mean \(F(0)\) at every radius. This explains why a continuation step matters.

### One continuation, one sequence

[Unified31](unified/Unified31.lean) defines a single function by taking the first applicable patch, proves genuine convergence of the measurement series near zero, and transfers the two means and the error formula to this function. [UnitDisk31](unified/UnitDisk31.lean) proves that such a patch exists locally at every point of the open unit disk. [Unique31](unique/Unique31.lean) applies the meromorphic identity theorem to propagate agreement near zero. The circle averages agree even if values on a discrete exceptional set differ.

[Join31](join/Join31.lean) proves existence of the meromorphic continuation and the identity for every continuation. It selects a radius in each consecutive gap. Strict ordering and the limit \(1\) of their bounding thresholds give the increasing sequence. The [existence and recovery audit](../../matrix/circle-joined-audit.json) reached 59,400 dependencies. The [sequence audit](../../matrix/circle-sequence-audit.json) reached 59,382. Both have zero missing edges. An [independent traversal](graph-check/Joined.log) verified the required paths and classified the cycles as inductives and constructors. [The first graph review](graph-check/Review.md) explains why checking the individual formulas alone would leave the common-function argument separate. The [selector proof](alternate/SelectorReview.md) concerns how to find radii using prefixes. It is separate from the Lean existence statement.

## The second root

The [level brackets](Verified.json) give the following first three thresholds.

| Root index \(j\) | \(\rho_j\) rounded | Cumulative count just after crossing |
|---:|---:|---:|
| 0 | 0.284230494878 | 1 |
| 1 | 0.441216321351 | 2 |
| 2 | 0.534532237389 | 3 |

Here
\[
 M(0.4)-M(0.5)=0.3871188040455677-0.0803103593993752i+\text{rounding},
\]
so that
\[
 u_1=5.86956037734761439408817256819284864
       +2.54488576688570932655597042567309972i+\text{rounding}.
\]
The numerical enclosures apply to the unrounded complex values. The displayed decimals are shortened for reading.

## How to evaluate the infinite cylinder directly

On the real line put \(t=e^y\), \(g(y)=\partial_y\log(1+t^2/\cosh^2 t)\), \(h(y)=e^{-y/2}g(y)\). Integration by parts in [the real Mellin integral](../quadrature/Report.md) gives
\[
 F(k)=\frac{\sin(\pi(1/4+ik))}{\pi}\int_{\mathbb R}h(y)e^{-2iky}\,dy .
\]
The logarithm is \(O(e^{2y})\) on the left and decays faster than any exponential on the right. The endpoint terms vanish. For \(|q|<e^{-\pi}\), absolute convergence permits summation inside the integral, yielding
\[
 G(q)=\frac1{2\pi i}\int_{\mathbb R}h(y)
 \left[\frac{e^{i\pi/4}}{1-e^{-\pi}q e^{-2iy}}
 -\frac{e^{-i\pi/4}}{1-e^\pi q e^{-2iy}}\right]dy .
\]
Moving the second integral down to \(\Im y=-v\) enlarges its geometric convergence disk to \(|q|<e^{-\pi+2v}\). The poles crossed are precisely \(y_j=\operatorname{Log}u_j-i\pi/2\). The residue of \(h\) there is \(e^{i\pi/4}c_j\). The orientation is bottom from left to right minus top from left to right. Moving the line contributes \(+c_j/(1-qz_j)\) to the continuation. The [independent contour review](contour-review/Review.md) checks the signs, the equivalent periodization and the vertical sides.

There is also a useful direct variable \(u=i e^y\), with \(B(u)=1-u^2/\cos^2u\). The new ray angle is \(\theta=-\frac12\log\rho\), starting at \(\pi/2\). For \(p=-1/2,0,1\) integrate outward on each ray and keep the starting ray fixed,
\[
 U_p(\rho)=\frac1{2\pi i}\left(
  \int_{\arg u=\theta}-\int_{\arg u=\pi/2}\right)
  u^p\frac{B'(u)}{B(u)}\,du
 =\sum_{\rho_j<\rho}u_j^p .
\]
The cosine poles are on the real axis outside this sector. Each zero encountered is simple since a simultaneous derivative zero for \(\cos u=\pm u\) would force \(\sin u=\mp1\), hence \(\cos u=0\) and \(u=0\), an impossibility. The small arc vanishes because \(B'/B=O(u)\). The large arc vanishes by exponential decay for each fixed positive lower angle. The three readings are precisely the amplitude, the integer count and the sum of the coordinates. Thus the last two can independently check the first.

[The ray script](Rays.py) sets \(u=e^{i\theta}a^2\) to integrate a meromorphic function of \(a\), with no singular square root at the origin. For all three rays tested, \(\sin\theta\ge1/3\). If \(x=|u|\ge30\), then
\[
 |\cos u|\ge e^{x/3}/3,\quad |\tan u|\le2,\quad
 |\cos^2u-u^2|\ge e^{2x/3}/18.
\]
Using \(B'/B=-2u(1+u\tan u)/(\cos^2u-u^2)\) bounds the absolute integrand including \(u^p\) by \(108x^3e^{-2x/3}\). Its integral from \(X\ge30\) to infinity is at most \(216X^3e^{-2X/3}\), since \(3/x\le1/6\). The code adds the resulting disk inside an enclosing square. It uses complex ball integration on the retained part and checks the real starting ray against the independent measurement \(F(0)\).

Both [136-digit](Rays136.json) and [220-digit](Rays220.json) runs passed. At 220 digits the second-root radii are below \(3.9\,10^{-199}\) from the amplitude and \(6.5\,10^{-201}\) from the coordinate moment. A [second integration](contour-review/Contour.py) instead closes a rectangle. It counts one root in each of two successive bands and checks the orientation at [128](contour-review/Contour128.log) and [192 bits](contour-review/Contour192.log). Neither calculation needs quartet roots as inputs. Direct access to the analytic kernel is essential to these particular numerical bounds.

## What happens to the uncertainty

A change to any finite set of samples adds a polynomial to \(G\). Both circle means change by the same constant, even if the altered values are huge. More generally [Observed31](mean/Observed31.lean) proves the exact error formula. If \(\sum_k |e_k|\sigma^k<\infty\) on the outer circle, both means gain \(e_0\), so their difference is unchanged. If only weighted square summability is known at a chosen radius \(R\), use circles strictly inside \(R\) for ordinary contour averages.

The engine audited [the agreement of the continuations](../../matrix/circle-origin-audit.json), [the inward pole mean](../../matrix/circle-outside-audit.json), [two circles for every fixed index](../../matrix/circle-recovery-audit.json) and [cancellation of the shared error](../../matrix/circle-noise-audit.json). The last two graphs reach 59,189 and 59,190 dependencies with zero missing edges. The [receipt check](mean/VerifiedAll.json) covers the 20 local and seven supporting declarations. The proof identifies the continued functions on the two annuli. The \(0.4,0.5\) bracket is separately certified with intervals.

There is a second exact characterization. Put \(E F(k)=F(k+1)\). If \(\rho_{r-1}\le R<\rho_r\), \(r>0\), and \(\sum_{k\ge0} R^{2k}|e_k|^2<\infty\), then for every complex polynomial \(P\)
\[
 \sum_{k\ge0}R^{2k}|P(E)(F+e)(k)|^2<\infty
 \quad\Longleftrightarrow\quad P(z_j)=0\quad(j<r).
\]
The first mode surviving the filter would prevent the weighted terms tending to zero, including at equality. If all these modes are erased, the next one decays geometrically with the weight. Shifts and finite sums preserve this error space. See the Lean proofs of [weighted_interval](lean/Growing31.lean) and [perturbed_interval](lean/Perturb31.lean), with [59,120](../../matrix/weighted-interval-audit.json) and [59,127](../../matrix/perturbed-interval-audit.json) reachable declarations respectively and zero missing edges. The least-degree monic polynomial is therefore exactly \(\prod_{j<r}(X-z_j)\). At \(R=1/2\) even a uniformly bounded additive error at every height qualifies.

A fixed relative tolerance per observation is a different experiment. For example \(\epsilon e^{i\omega k}F(k)\) creates a second copy of the fastest mode at a rotated phase. [The prefix review](review/Review.md) derives the consequence for a two-mode fit. A constant common multiplier leaves pole locations unchanged and multiplies every amplitude by the same factor, so amplitude recovery uses calibrated units. For a separately weighted degree-ten estimator the [independent bound](alt-review/Review.md) is
\[
 7.9719\,10^{-23}<|\widehat u_1-u_1|<8.7667\,10^{-23}
\]
for every integer endpoint at least 153 and every simultaneous relative perturbation of at most \(10^{-40}\). This includes the clean stream for those same weights. The nonzero lower bound measures a bias in that particular estimator. No such error floor is implied for the spectrum.

## Using only measurements

The simplest setting for a fixed index is [the unweighted prefix](Selection.md#removing-the-radius-choice-for-one-root). It uses every reading from zero to \(M\), fits a denominator of fixed degree greater than the target index, then combines the phase and amplitude. No pole or radius is supplied. At degree ten the second-root error was below \(1.85\,10^{-53}\) at \(M=203\) and \(7.35\,10^{-83}\) at \(M=320\), in [two precision runs and a root-equation check](UnitChecked.json). The tenth-root error in the latter fit was still \(0.005429\ldots\). The guarantee is for a fixed index as the prefix grows. The infinite circle identity, the finite fitting proof and these numerical measurements carry different kinds of evidence.

[The full-prefix proof and comparison](Prefix.md) explain the rational continuation used with measurements alone. Both the number of samples and the number of modeled modes matter. At the same last height, 203, the four-reading phase formula gave \(6.39846\,10^{-17}\) absolute error. All measurements from 0 through 203 and a ten-mode fit gave \(2.43679\,10^{-46}\) by amplitude and \(3.08337\,10^{-49}\) by phase as upper bounds. These measurements were computed to high precision, with no additional relative-noise allowance.

The [combined estimate](Prefix.md#removing-the-common-displacement) then cancels the pole displacement shared by the amplitude and phase. With ten modes at fitting radius 0.78 the absolute error is below \(5.48\,10^{-51}\) at endpoint 203 and \(7.05\,10^{-80}\) at 320. The [algebraic cancellation](blend/Blend31.lean) and explicit bound are Lean checked conditional on their input error decomposition and strip condition. The derivation of that decomposition from the fitted data is a written proof.

[Reproduction checks](Verify.py) compare both ray precisions, both measurement precisions, five fitting radii, the two extraction radii and the old formula on the same input enclosures. [Verified.json](Verified.json) stores the results. The [independent numerical referee](review/CausalReview.md) uses a different polynomial basis and encloses the roots directly in the \(q\)-plane.

## Outer edge

The [radius strip](../../../grand-rh-publish/lean/SuperZeta/MellinCylinderRotation.lean#L46) and horizontal bounds give \(|u_j|=\pi(j+1)+O(1)\) and \(\arg u_j\to0\). For any \(\phi\), take \(j+1\) nearest to \(e^{\pi m+\phi/2}/\pi\) as \(m\) tends to infinity. Then \(q_j\to e^{i\phi}\). Genuine poles accumulate at every point of the unit circle, preventing meromorphic continuation across any arc. This is a written boundary argument. Every fixed interior circle contains only finitely many poles.
