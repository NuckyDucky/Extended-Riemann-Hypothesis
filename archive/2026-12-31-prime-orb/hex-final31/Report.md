# One integer grid for the Super Zeta quartets

31 December 2026 · Local research record · Lean 4.37.0

For each fixed zero-based index \(n\), take \(2n+2\) consecutive **complex** readings of the unit-coupling relative Mellin correction on \(\Re s=1/4\). A determinant ratio followed by a rotated principal logarithm converges to the actual positive-quadrant cosine root \(u_n\) as the starting integer tends to infinity. The input is a single sequence shared by every index. It requires no earlier root estimates, no chosen derivatives and no lattice of increasingly fine steps.

[Checked statement](grid/UnitGrid31.lean) · [Final audit](grid/GridAudit.json) · [Local evidence](Verified.json) · [Six-slot relations](Fibers.md) · [Rational actions](Compatibility.md)

## Why the tail can be handled here

Lin Tao studies a constant in two competing records, each with up to \(L\) real damped oscillatory modes. Each physical mode contributes two complex exponentials. Taking a difference doubles the count again. The paper proves sufficiency of \(4L+1\) predetermined equally spaced readings at every positive horizon. Its matching necessity result assumes the stated priors, short horizons and small drift gaps. The annihilator can depend on both worlds. Coincident nuisance poles are legal. A pole sampled at the target itself would be a different matter. [Theorem 1 and equations 7–10](https://hexagonmath.org/pdf/2612.13378v1#page=3)

We use the polynomial identity rather than importing this sample threshold. For our problem the useful ingredient was already in the library. At \(T\ge100\), put
\[
 F(T)=\operatorname{Reference.entireCorrection}(1,1/4+iT),\quad
 M_j(T)=u_j^{-2(1/4+iT)},\quad R_j(T)=F(T)-\sum_{\ell<j}M_\ell(T).
\]
Write \(\theta_j=\arg u_j,\;g_j=2(\theta_j-\theta_{j+1})>0\). The local [MellinRootPeeling source](../../L37/revision-work/stable-ports/lean/SuperZeta/MellinRootPeeling.lean#L373) bounds the full remaining contribution,
\[
 |R_j(T)/M_j(T)-1|\le (100+3(j+1))\sqrt{|u_j|}(T+2)e^{-g_jT}.
\]
This incorporates the real root, conjugate, reference and zeta terms. Arbitrary unmodeled tails do not satisfy this bound. These \(u_j\) are the quartet coordinates from the cosine determinant. They are distinct from zeros of the Riemann zeta function. The separate integer Newton traces are moments of reciprocal **squared** roots indexed from \(n+1\), as recorded in [trace_moment](TraceAudit.json). They are a different input sequence.

## Three checked steps

**1. Erasing earlier modes.** At spacing \(h>0\) the \(j\)th shift node is \(z_j=\exp(-2ih\log u_j)\) with modulus \(e^{2h\theta_j}\). These moduli strictly decrease. The real-variable shift \(E\) on samples and the monic polynomial \(P_j(X)=\prod_{\ell<j}(X-z_\ell)\) give
\[
 P_j(E)F(T)=P_j(E)R_j(T),\qquad
 \frac{P_j(E)F(T)}{M_j(T)}\longrightarrow P_j(z_j)\ne0.
\]
There is no earlier amplitude in this filter. The [finite error theorem](MellinFilter31.lean#L82) bounds the absolute difference from \(M_j(T)P_j(z_j)\) by \(\prod_{\ell<j}(1+|z_\ell|)\) times the maximum absolute tail bound over the \(j+1\) tags. The proof uses [the earlier finite filter](../ellipse-research31/tao/Tao31.lean) directly. [Audit](FiniteAudit.json)

**2. Removing the input list of nodes.** Set \(H_0=1\) and
\[
 H_r(T)=\det[F(T+(i+j)h)]_{0\le i,j<r}.
\]
Apply the preceding filter to row \(i\) in the proof only. This row transformation is lower triangular with diagonal one. Divide each row by \(M_i(T)\). Its limit is the Vandermonde row \((1,z_i,\ldots,z_i^{r-1})\) multiplied by \(P_i(z_i)\). Consequently
\[
 \frac{H_r(T)}{\prod_{i<r} M_i(T)}
 \ \longrightarrow\ \left(\prod_{i<r} P_i(z_i)\right)\det[z_i^j]_{i,j<r}\ne0.
\]
Every needed determinant is eventually nonzero. In the quotient \(H_r(T+a)/H_r(T)\) the leading constant cancels. Dividing this quotient at sizes \(n+1\) and \(n\) cancels every earlier multiplier. [RawHankel31.lean](hankel/RawHankel31.lean) · [Audit](hankel/RawAudit.json)

**3. One grid and the correct branch.** Fix \(a=h=1\), start at a natural number \(N\), and set \(r_n=\pi(n+1)\). Use
\[
 Z_n(N)=\frac{H_{n+1}(N+1)H_n(N)}{H_{n+1}(N)H_n(N+1)},\qquad
 \widehat u_n(N)=\exp\left(\frac{\operatorname{Log}(Z_n(N)e^{2i\log r_n})-2i\log r_n}{-2i}\right).
\]
The existing theorem [recovered_radius_strip](../grand-rh-publish/lean/SuperZeta/MellinCylinderRotation.lean#L46) bounds \(|u_n|\) between \(r_n-\pi/2\) and \(r_n+1\). Thus both \(|u_n|/r_n\) and its reciprocal are at most two. After rotation the limiting exponent has imaginary part \(2\log(r_n/|u_n|)\) in \([-2,2]\), strictly inside the principal logarithm strip. Lean proves \(\widehat u_n(N)\to u_n\) as \(N\to\infty\). The [window proof](grid/UnitGrid31.lean#L86) shows that agreeing on \(N,\ldots,N+2n+1\) suffices. No minimality claim is made.

The existing proof of the radius strip uses recursive recovery. The theorem proving correctness is therefore linked to that earlier work. The [data](grid/DataAudit.json), [ratio](grid/RatioAudit.json) and [decoder](grid/DecodeAudit.json) definitions were audited separately. All three avoid the upper-root list, the filter poles and recursive readings. The catalogue's first cross-project lead for the Newton traces was [PairSpectrum.from_pair](../dottie-geometry/PairSpectrum.lean#L24). Fixed balance and the unit return multiplier give the characteristic equation and the squared coordinate of an unordered pair. That step provides a geometric interpretation, with no estimate for a Mellin remainder. The actual tail estimate comes from the earlier angular ordering.

## Finite checks and precision

[GridBalls.py](GridBalls.py) uses python-flint 0.9.0. It brackets each level by bisection and evaluates the modes in complex balls. It encloses \(F\) by adding the proven analytic remainder to the first \(n+1\) terms. Then it adds independent enclosures for errors of modulus at most \(10^{-p}|F|\) at each tag. Determinants use ordinary interval elimination, with no root corrections in the decoder. The script rejects pivots or denominators that may be zero and rotated inputs that may touch the logarithm cut. Two runs at [640](Balls.json) and [960](Balls960.json) decimal working digits agree on all reported exponents and displayed coordinates.

| Root index | Start | Tags | Tested relative error per tag | Enclosed absolute root error |
|---:|---:|---:|---:|---:|
| 0 | 100 | 2 | \(10^{-16}\) | \(<10^{-13}\) |
| 1 | 100 | 4 | \(10^{-40}\) | \(<10^{-1}\) |
| 1 | 200 | 4 | \(10^{-80}\) | \(<10^{-9}\) |
| 2 | 400 | 6 | \(10^{-160}\) | \(<10^{-10}\) |
| 3 | 600 | 8 | \(10^{-320}\) | \(<10^{-8}\) |
| 4 | 800 | 10 | \(10^{-320}\) | \(<10^{-6}\) |

These are sufficient test settings. A null entry in the JSON is an inconclusive enclosure. For index one, the \(10^{-40}\) setting certified a bound at 100 and failed to certify at 200. Increasing height improves tail separation but can bury the desired term under the larger earlier ones. The experiment uses root information to enclose the observations and compare to the answer. It does not independently evaluate the Mellin integral. The interval computation is outside Lean.

## Other transfers

* An Ju constructs systems with a represented-model obstruction detected by terminal connectivity of the odd-multiplicity edges over odd-degree coefficient fields. A path realizes the proper-subfamily phenomenon. [Theorem 1.2 and Corollary 1.3](https://hexagonmath.org/pdf/2612.13376v1#page=1) Our existing winding operators already have rational matrices. [Compatibility.md](Compatibility.md) proves a different, conditional obstruction to commuting with the rational Hamilton algebra. The minimum dimension is eight. Compare the separate [common-cycle constraint](../ellipse-research31/ju/Compatibility.md) on quaternion amplitudes.
* The additive relation paper gives the component formula for minimal generators. [Theorem 1.1](https://hexagonmath.org/pdf/2612.13351v1#page=2) Our [six-slot classification](Fibers.md) uses counts with replacement, the DB chart and multiplicative mod-nine tags. Three cubics become three quintics when the tags are retained. Opposite readings together determine the multiset. This analysis concerns the slot alphabet, distinct from the [full signed winding shells](../ellipse-research31/dijk/Relations.md). Both new applications are written arguments. [Fibers.py](Fibers.py) checks the latter slot calculation through length 12.

## Local reproduction

The shared Lean 4.37 checks and source receipts are in [MellinFilter31](Check3.log), [RawHankel31](hankel/Check2.log) and [UnitGrid31](grid/Check3.log). Earlier numbered attempts are superseded. The checks used [filter inputs](Inputs.json), [the filter link](hankel/FilterPin.json) and [grid inputs](grid/CheckInputs.json), in that order. For the grid module the broader joint SuperZeta library comes first because Lean resolves that top-level directory before searching for a particular submodule. The overlapping SuperZeta objects agreed by hash. The pinned library for future use is [GridPin.json](grid/GridPin.json).

Run from ERH-Local with a Python interpreter on PATH. The first two scripts use the standard library. The third requires python-flint.

~~~powershell
python -B work/hex-final31/Verify.py
python -B work/hex-final31/Fibers.py
python -B work/hex-final31/GridBalls.py 640
python -B work/hex-final31/GridBalls.py 960
~~~

To import the result in a separate, mutable consumer, use import UnitGrid31 and these ordered paths.

~~~powershell
$pin = Get-Content work/hex-final31/grid/GridPin.json -Raw | ConvertFrom-Json
$link = & ./work/lean-research-engine/Link-Proof.ps1 -Project $pin.project -Revision $pin.revision -Module UnitGrid31 | ConvertFrom-Json
& ./L37/Check-SharedLean.ps1 -Source ./Consumer.lean -ProjectLib $link.project_libs
~~~

The [evidence check](Verify.py) validates 20 axiom reports, captured source and object hashes, pinned manifests, 56 hardlink identities and eight complete audits. All project graphs are relative to the installed inputs. The engine marks the original import hashes as not separately certified and reports graph back edges for interpretation. No separate clean-room kernel replay or publication was performed. No result here bounds the outstanding signed arithmetic imbalance or excludes zeta zeros.
