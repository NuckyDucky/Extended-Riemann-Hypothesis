# Adversarial review of `castle/` (2026-12-23)

**Scope.** The castle README, Lean, scripts and JSON, including the new material: `offslice_hard`, `circle_stability`, `corner_gap` and the five new Lean theorems. Nick's baseline modules in `ERH-Local/L37/revision-work/verification/liu-cylinder/` were read in dependency order: DottieCircle, DottieWords, DottieGain, DottieShadow, DottieMarks, LiuRingPaint.

**What is in this folder.** All scripts here are the reviewer's own and are cited by name. Every number below comes from them.

| File | Status |
|---|---|
| `OffSliceCycle.lean` | Lean, compiled; log in `OffSliceCycle.log`, standard three axioms only |
| `det_check.py` → `det_check.json` | numerical |
| `logpolar_escape.py` → `logpolar_escape.json` | numerical; self-test in `logpolar_selftest.py` |
| `chaos_transverse.py` → `chaos_transverse.json` | numerical |
| `singular_split.py` → `singular_split.json` | numerical |
| `corner_phase.py` → `corner_phase.json` | numerical |

---

## A. Overlap with Nick's modules: what is already there and what is new

| Castle claim or theorem | Already in Nick's modules? | Verdict |
|---|---|---|
| `exp_slice`, `mul_slice` (the slice is invariant) | `DottieCircle.cap_planar` for L = iy, and `DottieSlice.cap_slice`/`cap_limit_slice` (commuting form, any L) | Duplicate |
| `exp_im_scale`, `exp_imJ/K`, `omega_step` | `DottieWords.normal_exp` (with `gain` in place of κ) together with `normal_left` | Duplicate in substance. See A1 for one small improvement |
| `mul_perp` | `DottieWords.normal_left` | Duplicate |
| `omega_two_step` (explicit, any slice L) | `DottieWords.normal_word`, which is existential with c real and covers any word; `DottieGain.exact_factor`, which is explicit for L = iy | Mild generalization: explicit two-step factor for every slice L |
| `fold_multipliers` (transverse = tan² d) and `fold_transverse_lt_one` | `DottieGain.factor_value` gives tan² u at every centerline fixed point, not only at the fold. `transverse_below_one` and `transverse_at_quarter` (= 1 at u = π/4) are also there | Duplicate. Nick's version is stronger |
| `transverse_deriv` | `DottieGain.gain_limit` is stronger: it is the limit of the exact two-step ratio from every off-plane direction | Mostly duplicate. See A1 |
| `kappa_le_norm_exp`, `kappa_neg_iff` | not stated. Both are one-liners | New but small |
| `im_norm_sq_step` | related to `DottieShadow.projection_defect`, but not the same statement | New: it is the closure statement for the U(1) quotient |
| `readout_blind` | identical to this session's own `SuperZetaGauge.readout_eq` | Duplicate |
| `turn_reads_perp` | `GaugeTurn.gauge_pure` with X = i (the commutator is 2X×q) | Duplicate in substance |
| third label ε = (−1)^{N₋} | It is the sign of the real scalar `c` in `normal_word`. Nick proves c is real but never names its sign or maps it | New as a named label and a map. See item 4: it is not yet an invariant of a cycle |
| off-slice scans; repelling circle (`circle_stability`) | `live_points`/`at_fold` give the circles. `Spire.md` line 29 says explicitly: "This construction gives no basin of attraction or classification of every fixed state." | New, and it fills a gap Nick named. Item 6 turns it into a theorem |
| `corner_gap.py` | no counterpart | New, but the decay it shows is forced by symmetry (item 9) |

**A1. One real improvement over Nick's definition.**
- Nick's `gain x = e^{re}·(sin‖im‖/‖im‖)` equals 0 on the real axis, because Lean defines 0/0 = 0.
- `normal_exp` is still true there, because `normal x = 0` at those points.
- But any derivative statement built from `gain` would be **false** at real points, where the true transverse factor is e^{re}.
- The castle's κ uses `Real.sinc`, which equals 1 at 0, so `transverse_deriv` is correct at real points.
- *Next step:* if Nick's gain is ever used for linearizations, switch it to sinc.

---

## B. The castle claims

**1. Claim: the slice span(1, i) is invariant.**
- **Verdict:** correct, and a duplicate (see A).
- **Challenge:** none.

**2. Claim: the transverse factor is the real κ(z) = e^{Re z}·sinc|Im z|.**
- **Verdict:** correct.
- **Missed simpler explanation.** Write a quaternion as a 2×2 complex matrix, ℍ ⊂ M₂(ℂ) = ℍ⊗ℂ. A slice point z is then diag(z, z̄), and
  - κ(z) = (e^z − e^{z̄})/(z − z̄) = ∫₀¹ e^{(1−t)z̄ + tz} dt.
  - This is the divided difference [z, z̄]exp, i.e. the off-diagonal (Daleckii–Krein) entry of D exp.
  - It explains κ in one line and proves |κ| ≤ e^{Re z} by Hermite–Genocchi.
  - It also exhibits F as the restriction of a **holomorphic** map on (M₂ℂ)² to its real form ℍ². The upper-triangular matrices form an invariant holomorphic sub-bundle, and κ is the cocycle on its fibre.
- **Challenge.** How might the complexification be used? The complexified F̂ is holomorphic on ℂ⁸. Its diagonal part is spire_L × spire_{L̄}, and the triangular part is a linear skew product. Ask which results about holomorphic skew products (fibrewise Lyapunov exponents, Jonsson's results for polynomial skew products) transfer to a statement about ℍ².

**3. Claim: |λ⊥| ≤ |λ∥|.**
- **Verdict:** correct, but overclaimed in its wording, and the numerical check proves nothing.
- **The wording.**
  - For even F-period p the monodromy is diagonal. Its two entries are the multipliers of two different G-cycles (item 4), so there are two in-slice multipliers.
  - The README's single "|λ∥|·∏ₙ|sinc|" must be read eigenvalue by eigenvalue, with the product taken over the half-steps of that chain.
- **The check.**
  - `castle_map.py` computes `lperp = lpar + Σ log|sinc|` by construction.
  - So "0 violations" only checks that log|sinc| ≤ 0. It is a tautology, not evidence.
- **Fix.** Restate the claim per G-cycle and drop the violation count.

**4. Claim: the third label is ε = (−1)^{N₋}.**
- **Verdict:** correct as a parity, but **not an invariant of a cycle.** It mixes two independent objects.
- **The decoupling.** F² decouples as (P, Q) ↦ (G(P), H(Q)), where G(P) = exp(L·exp(−LP)) and H is conjugate to G by φ(P) = exp(−LP).
  - From (1, 1), the even P-chain is the G-orbit of 1.
  - The odd P-chain is the G-orbit of exp(L) = G(0).
  - 0 and 1 are the two singular (asymptotic) values of G.
- **What ε actually is.** An F-cycle is a pair of G-cycles, one per singular value, and N₋ = Σ_s (p/2m_s)·N₋(s), where m_s is the G-period of cycle s.
- **Evidence (`singular_split.py`).**
  - Every sampled pixel of F-period 4 (300 of 300) is a G-fixed point paired with a G-2-cycle.
  - Hence ε there reads **only the 2-cycle's** parity. The fixed point enters twice and cancels.
  - No pixel with odd N₋ at period 6 has both singular orbits on the same G-cycle.
  - The castle map has **0 pixels of F-period 2**. So the README's "large period-2 side bulbs" are F-period-4 regions, where one singular value goes to a G-2-cycle.
- **Next step.** Use the intrinsic labels (m₀, ε₀; m₁, ε₁), one pair per singular value, with ε_s the parity over one G-period. These are the "two periods" plus two signs. Then retest whether ε_s is constant on hyperbolic components of each singular value.
- **Simpler description of the stripes.** The boundaries are where a cycle point exp(z_n) is a nonzero real number with |Im z_n| ≥ π.

**5. Claim: the transverse multiplier at the Dottie fold is tan² d.**
- **Verdict:** correct, and a duplicate of `DottieGain.factor_value`.
- **Check.** The algebra was rechecked: −L²·κ(z₁)·κ(z̄₁) = y²e^{2 sin d}·sin²d/d² = tan² d.
- **Note.** The Lean statement is pure real algebra. Its link to F is only in the docstring, whereas Nick's version is tied to the actual fixed point.

---

## C. Off-slice dynamics

**6. Claim: no off-slice attractor exists (offslice_scan and offslice_hard: 0 persistent off-slice orbits).**
- **Verdict:** for periodic and relative-periodic orbits this is now a theorem, up to one numerically checked lemma. Chaotic attractors remain open.
- **Step 1, Lean (`OffSliceCycle.offslice_return_stretch`, compiled).**
  - Take L in the slice, ℓ(L) ≠ 0, ω(P) ≠ 0, and suppose ‖ω‖ returns after one paired step. That covers a fixed point, a fixed point up to a turn about i, and Nick's `live_points` circle.
  - Then ‖L‖²·‖Q′‖·‖P″‖ > 1. The transverse product is exactly 1, and `kappa_lt_norm_exp` makes |κ| < ‖exp‖ strictly off the real axis.
  - At an attracting slice cycle the same product is |λ∥| < 1.
  - So an off-slice return needs the slice-conformal stretch to exceed 1.
- **Step 2, a lemma checked numerically (`det_check.py`; relative error 3·10⁻¹⁴ on 2000 random Y).**
  - det D exp(Y) = e^{4 Re Y}·sinc²|Im Y|.
  - Proof sketch: D exp is conformal with factor e^{Re} on the slice ℂ_{u(Y)} through Y, and is the scalar κ on its orthogonal plane.
- **Consequence.** Every off-slice relative cycle has |det D(return)| = ∏_k sinc(ρ_k)^{−2} > 1, where ρ_k = |Im(c_k X_k)|. The U(1) direction has multiplier exactly 1, so some other multiplier exceeds 1 in modulus. No off-slice periodic or quasi-periodic orbit attracts.
- **Cross-checks.**
  - Newton's method in the U(1) quotient found 461 off-slice relative cycles of G-period 1 to 3 at random L. The determinant identity holds to 3.5·10⁻¹².
  - **All 461 are full repellers**: every non-neutral |multiplier| exceeds 1, the smallest being 1.001, and there are no saddles. Newton's method finds saddles as readily as repellers, so the absence of saddles means something.
  - The researcher's own `circle_stability.json` matches the formula, |det| = sinc(r)^{−4}: 1.9945 predicted against 1.9946 measured at r = 1, and 5.1135 against 5.1136 at r = 1.5.
- **Unified picture.**
  - Nick's circle is born from the slice at u = r = π/4, where `transverse_at_quarter` gives factor 1 and `level(π/4) = height(π/4)`, as in the proof of `fold_above`.
  - There the slice point's in-slice G-multiplier is (u/cos u)² = π²/8 ≈ 1.234, so the slice point is already repelling.
  - |det| is continuous through the branch point: sinc(π/4)^{−4} = (π/4·√2)⁴ = 1.522 on both sides.
  - So the off-slice circles are the U(1)-symmetric transverse bifurcation of repelling centerline fixed points.
- **Challenges.**
  1. How might you prove the full-repeller conjecture (no saddles)? Look for an invariant cone field. The least-stretched plane at each step is the perpendicular plane, which contains the U(1) direction. Its stretch multiplies to exactly 1 around the cycle (Lean, step 1). The candidate cone is the complement of that plane.
  2. How might you exclude chaotic off-slice attractors? Suppose A is compact, invariant, off the slice, and has a trapping neighbourhood U on which F is injective.
     - Every invariant measure on A has ∫log|det| = 2·E[−log|sinc ρ|] > 0. This follows from telescoping log|ω|, which is bounded on A.
     - That bound is uniform, because ρ ≥ |L|·min_A|ω| > 0.
     - Then vol Fⁿ(U) = ∫_U |det DFⁿ| → ∞, which contradicts Fⁿ(U) ⊂ U.
     - exp is injective on {|Im| < π}. **So an off-slice attractor must visit |Im(cX)| ≥ π**, the same winding that creates ε = −1. This is a concrete place to search, and a Lean target: formalize the volume argument under the hypothesis ρ < π.
  3. Lean target: prove det D exp in Lean, via `hasFDerivAt` of `NormedSpace.exp` on ℍ (Mathlib has `hasFDerivAt_exp` for commuting cases only). Alternatively, prove only the conformality of D exp on ℂ_u plus the scalar action on its orthogonal plane.

**7. The "escaped 17% / 41%" outcome is mostly a floating-point artefact.**
- **Verdict:** the scans' interpretation was wrong.
- **The cause.**
  - In `offslice_scan.py` and `offslice_hard.py`, an overflow in |Im| gives r = inf, then sin(inf) = NaN, and NaN is absorbing.
  - But in an exp map an orbit that becomes huge usually **comes back**. When Re(cX) → −∞, exp(cX) → 0, and the next state is exp(0) = 1. That is the slice singular value, and the transverse part has been multiplied by about e^{Re}, i.e. almost annihilated.
- **Evidence (`logpolar_escape.py`).**
  - The rerun stores each quaternion as (log|X|, unit). An unresolvable phase (ρ > 10¹⁵) is replaced by a uniform random phase; that is a statistical model of those excursions. The self-test against direct iteration gives relative error 5·10⁻¹¹.
  - The rerun used the same window, box and seed scheme as offslice_hard (R = 2).
  - **42.0% of starts had an excursion above 10¹⁰⁰**, matching the 41% "escaped". **Only 3.4% were still huge in the last 200 steps.** **96.6% ended on the slice** (perp < 10⁻¹²), and 0 ended off the slice.
- **Proof strategy suggested by this (reinjection).**
  1. G has finite singular set {0, 1}, so it is of class S. By Fatou, every attracting slice cycle attracts one of the singular orbits.
  2. Transverse attraction at the cycle (item 3) plus continuity gives an open 4D neighbourhood of the slice basin inside the 4D basin. That neighbourhood contains a ball around the singular value 1.
  3. Any orbit that enters {Re(cX) < −M} lands within O(e^{−M}) of 1 and is captured.
  4. What remains is a recurrence statement: almost every orbit enters {Re(cX) < −M} or approaches the slice cycle directly. That is the quaternionic analogue of the Lyubich and Rees ergodicity results for e^z.
- **Test.** Measure the first-entry time into {Re(cX) < −M}. The prediction is that every bounded-but-not-captured start enters it.
- **Falsifier.** A positive-measure set of starts whose log-modulus stays above some −M forever while staying off the slice.

**8. Is "to slice" the same as "to an attractor"? Not always, though here the difference is tiny.**
- **The identity.** On the slice, χ⊥ − χ∥ = E[log|sinc Im z|] ≤ 0 for every invariant measure, with equality only on the real axis.
- **So a chaotic slice set can be transversally attracting.** 4D orbits would then collapse onto slice chaos without converging to a cycle.
- **Evidence (`chaos_transverse.py`).**
  - 0.96% of slice starts are bounded and aperiodic; the window is [−3, 3]×[0, 3] with 8 starts per L.
  - Only 4 of them have χ∥ > 0.01, and all 4 have χ⊥ < 0.
  - The median gap χ∥ − χ⊥ is 0.67.
- **Next step.** Report "converged to a cycle" separately from "perp → 0". Map the parameters where χ∥ > 0 > χ⊥: there the slice's Julia-type set attracts transversally, which is a riddled-basin or blowout setting.

**9. `corner_gap.py`: the decay to −0.008 is forced, and the experimental design halves the information.**
- **The decay is forced.**
  - (j, 1) and (−j, 1) are exchanged by the half-turn about i, which commutes with F and fixes the slice.
  - The same holds for ±k, via the quarter-turn.
  - So their states stay at distance 2|ω_n| → 0, and `zero_pair_gap` forces the gap to be ≤ 0.
  - Measured in `corner_phase.py`: the final states of ±j and ±k coincide **exactly** (distance 0.0) in all 236 cases.
- **The design halves the information.**
  - Starting at (c, 1) puts the paint into only one of the two decoupled chains. The chain started from Q₀ = 1 is common to all four corners.
  - The slice corners 1, i, −1, −i reached one common limit in 213 of 236 cases. No case gave a strict gap: every gap was ≤ 0 up to rounding.
- **Reading.** The castle flow is a gauge-fixing flow. It removes the turn component, which is exactly what `GaugeTurn` says carries the gap. It cannot create a gap in its limit.
- **How might you get one anyway?** Read before collapse, as `DottieMarks` already requires ("these probes require the state before loss of its transverse components"). Or use reads that break the U(1), such as right multiplication (`mark_right`). And paint both chains, starting at (c, c′).

**10. The scan grids never sample the centerline Re L = 0.**
- **The gap.**
  - `offslice_scan` uses 300 x-points on [−1.25, 1.25], and `offslice_hard` uses 320 on [−3, 3]. Both have an even number of points, so neither contains 0.
  - Nick's off-slice fixed circles exist only on the centerline. By `DottieWords.closure_condition`, genuinely periodic off-plane returns need Lⁿ to be real.
- **Why it does not change the conclusion.** Item 6 shows the circles repel, and by continuity so do the relative equilibria they become off the centerline.
- **Next step.** Still add Re L = 0 and the rays arg L ∈ πℤ/n to any future grid. These are the only places where genuine (non-relative) off-slice cycles can exist.

---

## D. Item 3 of the brief: NoCrossing ("no existing independent result proves it")

**11. Claim: the F₂ count of 2 terms at w = 1 is evidence about the crossing.**
- **Verdict:** unsupported as evidence of growth.
- **Why.** Write the four-cycle bonds as i, j (size 2^u) and a, b (size 2^v).
  - In the flattening {x₁x₂}|{x₃x₄}, a term has rank ≤ 4^v. In {x₁x₄}|{x₂x₃}, it has rank ≤ 4^u.
  - The crossing has rank 4^w in both.
  - One (u, v) = (0, w) term plus one (w, 0) term already passes both flattening bounds.
  - So "2" is exactly the trivial flattening bound and says nothing about exponential growth.
- **How might you go further?**
  1. **w = 2 by SAT or ILP, not by enumerating 2^{256} states.** A term with u + v ≤ 2 has at most 4·(4·2^u·2^v) ≤ 64 table bits, and the 256 target equations are quartic over F₂. Asking "is r = 2, 3, 4 possible?" is well within a modern SAT solver's reach.
     - If the minimum at w = 2 stays near 2–4 while the sector count is 4, the exact F₂ shadow is not exponential, and (N) must get its strength from the approximation regime.
     - If it jumps, that is the first growth datum.
  2. **Exact shadow (field rank).** Ordinary flattenings provably fail. The standard next tool is the Koszul–Young flattenings (Landsberg–Ottaviani), which beat flattening bounds for tensor rank. Look for a subadditive invariant μ with μ(term) ≤ 2^{u+v} and μ(X_w) ≥ 2^{(1+δ)w}.
  3. **The mod-ℤ regime.** Adding integer tensors destroys rank arguments over ℝ. Invariants must be ℤ-periodic, so test characters e(k·Φ). Any lower bound on |E e(k·Σ terms)·(target phase)| that grows with the four-cycle complexity is a discrepancy-method argument. Ask whether four-cycle bond structure caps such correlations, the way cylinder intersections are capped in multiparty communication complexity. This is not done anywhere, but it is the shape a proof of (N) would take.

---

## E. Tying the off-slice labels to the prime cylinder: concrete links and their falsifiers

**12. L1 (theorem level, negative): parameter painting is blind beyond (Re L, |Im L|).**
- **The claim.** Conjugation u(·)u⁻¹ commutes with exp and fixes (1, 1) (`DottieTilt.move_step`). So every castle label from (1, 1) is a function of L up to conjugation, i.e. of (Re L, |Im L|).
- **For Q₈.** If prime p is painted by the parameter L_p = y·g_p with g_p ∈ Q₈, the labels see only {1}, {−1} and {±i, ±j, ±k}. That is coarser than the Q₈ conjugacy classes.
- **Consequence.** By `zero_pair_gap` and `class_reading_gap`, parameter-painted labels never give a strict four-point gap.
- **Falsifier.** None; this is a theorem to state in Lean (one line from `move_step`).
- **How might you overcome it?** Paint the state, not the parameter, and read before collapse (item 9).

**13. L2 (exact, testable): the readout sees the ink only at second order, except at real crossings.**
- **The structure.** The slice part of exp(cX) is e^u(cos ρ, sinc(ρ)·v), with ρ = √(v² + |c|²|ω|²).
  - So the Super Zeta readout D of the next state depends on the ink ω only through |ω|², a deviation of O(δ²) for a perturbation of size δ.
  - The exception is near v = Im(cX)|_i = 0, where ρ ≈ |c||ω| and the dependence is first order.
  - This is the dynamical form of `GaugeTurn`: the nilpotent (ε² = 0) turn is invisible to D, and the castle carries the ink to D only through the square.
- **Test.** Perturb a slice orbit by δ off the slice and fit the exponent of the readout deviation. Predicted: 2 generically, 1 on the set where some half-step has Im = 0.
- **Falsifier.** A generic exponent of 1.

**14. L3: the two singular values are the cylinder's two chains; ε_s is a winding parity of the Dottie phase.**
- **The structure (verified, item 4).** The orbit of 1 and the orbit of 0 (via exp(L)) are the castle's two independent data.
  - Both singular values are real, so both are fixed by every repainting and by every turn. They are "class" data in the sense of `GaugeTurn`.
  - ε_s = (−1)^{#half-steps with Im z ∈ (2k−1)π + (0, π)} counts the odd half-turns of the in-slice phase.
  - On the centerline the Dottie return is the turn e^{iθ}, θ = e^{−sin d}·Q (`dottie_return_unit`). There ε flips exactly when θ crosses πℤ∖{0}, at half the marked-height spacing T = πk/Δ.
- **Test.** Along the centerline y ∈ (0.5, 1.57), compute (m_s, ε_s) per singular value and overlay the zero sets of sin θ_n.
- **Falsifier.** A flip of ε_s that is not at such a crossing would mean the stripes are not winding parity. Any such flip contradicts κ's formula, so in practice this is a consistency check rather than a new law. To make the link arithmetic, define the paint so that θ_n is the cylinder's height phase T·Δ_p for a prime p, then test whether Σ_p ε_s(p) tracks the parity count of the marked heights.

**15. What does not tie the castle to arithmetic.** Two claims in the README should stay out:
- "A real ±|·| attached to each step, much as Frobenius signs attach to primes." With L1 and item 9 this is now negative: the castle flow destroys the turn data that carries Frobenius non-commutativity.
- The resemblance tan(π/8) = √2 − 1, the normalized corner gap, beside the π/4 transverse threshold. There is no mechanism behind it.

---

## Priorities for the researcher

1. Fix the escape artefact (item 7) and restate the scan results.
2. Replace ε by the per-singular-value labels (m_s, ε_s) (item 4).
3. Prove det D exp in Lean, or the volume argument under ρ < π, to close item 6.
4. Tie the castle to the cylinder through state painting read before collapse (items 9 and 12). Parameter painting is provably class-blind.
5. NoCrossing: SAT at w = 2, then Young flattenings (item 11).
