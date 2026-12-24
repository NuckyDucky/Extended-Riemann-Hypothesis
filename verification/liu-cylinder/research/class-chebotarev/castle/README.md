# The quaternion spire: what was already proved, and what this round adds

*23 December 2026. Revised after Nick pointed out that the liu-cylinder Dottie family already formalizes most of this. All repository paths below are relative to `ERH-Local/L37/revision-work/verification/liu-cylinder/`. Before this revision I searched `REPO-INDEX.tsv`, an index of 886,680 declarations built with `../tools_build_index.py`.*

![Spire, sign label and transverse depth](castle_labels.png)

## Already in Nick's repository (credit; my local Lean re-proofs are duplicates)

| Result | Existing theorem | My duplicate in `QuaternionCastle.lean` |
|---|---|---|
| The complex recurrence is the restriction of the quaternion one | `DottieWords.restriction`, `exp_put` | `exp_slice`, `mul_slice` |
| The slice relative to L stays invariant, and the cap stays in it | `DottieSlice.inSlice`, `cap_slice`, `cap_limit_slice` | — |
| Exact perpendicular exp update with real gain e^{Re}·sin‖Im‖/‖Im‖ | `DottieWords.gain`, `normal_exp` | `kappa`, `exp_im_scale`, `exp_imJ/K` |
| Left multiplication acts as complex multiplication on the normal plane | `DottieWords.normal_left` | `mul_perp` |
| Any signed word: ω(run) = c·L^{\|w\|}·ω(x) with c real | `DottieWords.normal_word` (more general) | `omega_step`, `omega_two_step` |
| Closed radial reduced system in any transverse dimension | `hankel/DottieDimensions` (`T`, `pair`, `two_steps`) | `im_norm_sq_step` |
| U(1) equivariance under turns that fix L | `DottieTilt.turn_step`, `move_step`; `DottieSlice.move_iter` | — |
| Paired transverse factor; tan² u on the centerline; limit from any off-plane direction | `DottieGain.exact_factor`, `factor_value`, `gain_limit` | `transverse_deriv`, `fold_multipliers` |
| tan² d < 1 at the Dottie number; neutral at u = π/4 | `DottieGain.transverse_below_one`, `transverse_at_quarter` | `fold_transverse_lt_one` |
| An explicit off-plane fixed circle at L = i·level(r), π/4 < r < π/2, at the fold's height | `DottieCircle.fixed`, `off_plane` | — |
| Infinitely many far off-plane fixed circles at every centerline height, and tilted versions | `HigherCircles.far_circle`, `all_tilt` | — |
| Hidden coordinates recovered by j-probes and dual numbers | `DottieMarks.probe_reads`, `tag_signed`, `mark_right`; `DottieRotor` | `turn_reads_perp` (weaker) |
| The shadow loses exactly the squared radius | `DottieShadow.projection_defect`, `ring_readout` | — |
| **Prime-cylinder link:** primes painted on two perpendicular radii of the fixed circle, sharing one shadow; the readings give split and nonsplit masses; equal to Liu's discrepancy; same test | `LiuRingPaint.same_shadow`, `live_points`, `read_eq`, `channels`, `exact`, `same_target`; `LiuRingChord` | — |

## What this round adds (labelled by status)

**Exact, small (Lean, `QuaternionCastle.lean`, standard axioms only)**
- `kappa_le_norm_exp`: |gain(q)| ≤ ‖exp q‖. So along any cycle |λ⊥| = |λ∥|·∏|sinc(Im zₙ)| ≤ |λ∥|, and every attracting planar cycle is attracting transversally. The index shows no prior inequality of this form.
- `readout_blind`: the Super Zeta readout ignores the normal plane. This restates my earlier `SuperZetaGauge.readout_eq`.

**Numerical: new, not proofs**
1. **Sign map** (`castle_map.py`, 955,086 resolved parameters, RTX 4070 Ti SUPER). This maps the sign ε of the real scalar c in `normal_word` over one cycle across the spire.
   - ε = −1 on 9.2% of resolved parameters.
   - It cuts the side regions into stripes along the curves Im zₙ ∈ πℤ∖{0}. **Correction (review item 4):** these are period-**4** regions, not period 2; the colour scale is log₂ of the period. In them the two halves of the (P,Q) orbit start from the two singular values 0 and 1 of the two-step map G and land on different G-cycles, a fixed point and a 2-cycle (`review/singular_split.json`, 300/300 sampled pixels). So ε is not a label of a single cycle. The right labels are a pair (m_s, ε_s), one period and one sign for each singular value s ∈ {0, 1}.
   - There are 0 violations of |λ⊥| ≤ |λ∥|.
   - The prediction matches direct quaternion iteration to 3.4×10⁻¹⁵ (`transverse_check.py`).
2. **No off-plane attractors found** (`offslice_scan.py`, `offslice_hard.py`).
   - About 2 million random quaternion starts, with L over [−3,3]×[0,3] and starts up to size 6.
   - Every bounded orbit collapses onto the slice within about 100 steps. No orbit stays off it.
   - **Correction (review item 7):** the "escaped" class, 17–47%, was mostly a floating-point artefact. Once |Im| overflows, sin(∞) gives NaN, and NaN never goes away. A real orbit that blows up usually falls back through 0 and lands on exp(0) = 1, which is on the slice. The reviewer's log-polar model stores each quaternion as (log of its size, unit direction) and draws random phases where float64 cannot resolve the angle; it is a statistical model, not exact orbits. Under it, 42% of starts pass through values above 10¹⁰⁰, but **96.6% end on the slice, 3.4% are still huge in the last 200 steps, and 0 stay off-slice** (`review/logpolar_escape.json`).
   - Only 79% of collapsed orbits reach the same attractor as their shadow start. So the 4D start carries basin information that the shadow loses.
3. **Every known off-plane fixed circle repels.** This is the first stability data for Nick's circles; the index has no stability results for them.
   - `circle_stability.py`, on the `DottieCircle.fixed` family: for every r from 0.79 to 1.55, six of the eight Jacobian eigenvalues have modulus between 1.055 and 1.341.
   - The other two are exactly +1 and −1: +1 along the U(1) orbit, and −1 in a direction orthogonal to it.
   - `far_circle_stability.py`, on `HigherCircles.far_circle` at the fold height: six eigenvalues of modulus about 4.0 (r ≈ 7.5), 6.0 (r ≈ 13.9) and 7.7 (r ≈ 20.2).
   - So the explicit 4D invariant sets are **repellers**. That is consistent with point 2.
4. **The corner gap is destroyed by the dynamics** (`corner_gap.py`). The review shows this is forced by symmetry: the ±j and ±k starts reach identical states (236/236), and a start (c, 1) shares half its orbit across all corners. Painting through the parameter L sees only Re L and |Im L|. So to reach the cylinder, paint the **state**, both halves, and read it before it collapses (review items 9 and 12).
   - Starts: the quaternion corners ±i, ±j (Liu's square, normalized gap √2 − 1), each paired with Q = 1.
   - At the fold the gap falls from 0.293 to −0.008, because the U(1)-conjugate pair ±j merges in the slice.
   - At L = −0.45+0.5i it falls to 0.
   - At the other test values of L the orbits reach magnitudes beyond double precision.

5. **No off-slice periodic or relative-periodic orbit can attract.** This is the reviewer's result, and I checked both parts independently.
   - The Lean part is `review/OffSliceCycle.lean`, with standard axioms only: `offslice_return_stretch` and `kappa_lt_norm_exp`.
   - The other part is det D exp(Y) = e^{4 Re Y}·sinc²|Im Y|. It is verified numerically (autograd, 200 random Y, error 4.7×10⁻¹⁴) but not yet in Lean.
   - Together they give |det| = ∏ sinc(ρ_k)^{−2} > 1 on any off-slice relative cycle, so it cannot attract.
   - This matches every eigenvalue product above, for example sinc(0.8)⁻⁴ ≈ 1.546 at r = 0.8.
   - Still open: chaotic off-slice attractors. The volume argument rules them out wherever the step map is injective, so any such attractor must reach |Im| ≥ π.

*Definitional note (review):* the repository's `gain` is 0 on the real axis because Lean defines 0/0 = 0. The sinc form κ has the correct value e^{Re} there. The existing theorems are unaffected, because they only use points with Im ≠ 0.

## What this means for the cylinder link
`LiuRingPaint` paints primes on the `DottieCircle` fixed circle, and that circle repels in six directions. So the painted states are **unstable records**:
- Forward iteration of the spire map drives them to the slice, where the readout sees only the shadow and the split/nonsplit tag is lost.
- Backward iteration contracts onto them.
- A small displacement from the circle grows by a factor of 1.055 to 1.341 per step.

Open questions this raises, not answered here:
- Can the inverse dynamics (`research/DottieDecoder.reverse_step`, `backward`) act as a contraction that stabilizes painted records?
- Does the expansion rate give a quantitative amplification of an arithmetic discrepancy encoded as a displacement from the circle?

Nothing here derives Liu's inequality from the dynamics.
