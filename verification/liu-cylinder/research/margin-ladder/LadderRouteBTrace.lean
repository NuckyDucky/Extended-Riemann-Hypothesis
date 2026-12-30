import Mathlib
import GreenGridTranslate
import GreenGridStrip
import FieldPolynomial
import RelativeMass

/-!
# Theorem R: a Chebotarev bound with error gives the margin guard

Private research file, 23 December 2026. It is the reverse of
`LadderLink.margin_clear`.

The premise is an explicit hypothesis, `ClassBound K g β`. It says
`θ_g(x) = ∑_{p ≤ x} mass g p log p` equals `x/d + O(x^β log² x)`.
Nothing here derives it from a zero-free region.

The conclusion is OpenAI's guard `MarginGuard K J use`, as translated in
`GreenGridTranslate`. It is reached through three steps:

* `average_le` (Fubini): on one interval `[a₁, a₂]` of `H`, the integral of
  the dilated band weight equals an integral over the log core of single
  window sums `X e^(v-a₂) < p ≤ X e^(v-a₁)`. The core has log measure at
  most `log q`. The number of core intervals never enters.
* `window_le` (Abel summation): the premise bounds every such window by
  `ℓ/d + 1/(dA) + C A^(β-1) log² B (2 + ℓ)`.
* `exponent_step`: if `β < 1/2 + 25/(J+49)`, these errors fall below
  `c α b/m` at every late scale.

Only an upper bound on the windows is used. The guard is shown for every
base `q ≥ 2` and margin `α > 0` at every late power (`along_of_class_bounds`).
`MarginGuard` itself is then the case `q = 2`, `α = 1/2`.
-/

open Real MeasureTheory Set Filter
open scoped Topology

namespace LadderReverse

/-- `(t - 1) / t ^ 2`, so that OpenAI's `dLog p = dl p * log p`. -/
noncomputable def dl (t : ℝ) : ℝ := (t - 1) / t ^ 2

/-- `∑_{n ≤ x} c n`, the counting function of Abel summation. -/
noncomputable def theta (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k

noncomputable def reverseCut (J : ℕ) : ℝ := 1/2 + 25/((J:ℝ)+49)

theorem reverse_exponent (J : ℕ) (β : ℝ) :
    (2*(J:ℝ)+100) * (β - 1) + 2*(1 - β) < 1 - J ↔ β < reverseCut J := by
  unfold reverseCut
  have h : (0:ℝ) < (J:ℝ) + 49 := by positivity
  have e : (1:ℝ)/2 + 25/((J:ℝ)+49) = ((J:ℝ)+99) / (2*((J:ℝ)+49)) := by field_simp; ring
  rw [e, lt_div_iff₀ (by positivity)]
  constructor <;> intro h' <;> linarith

theorem dl_hasDerivAt {t : ℝ} (ht : t ≠ 0) : HasDerivAt dl ((2 - t) / t ^ 3) t := by
  have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1:ℝ)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h := h1.div h2 (pow_ne_zero 2 ht)
  unfold dl
  convert h using 1
  field_simp
  ring

/-- Partial summation against `(t-1)/t^2`. If `|θ(x) - x/d| ≤ C x^β log² x` for `x ≥ x₀`,
then the weighted sum over `A < n ≤ B` exceeds `log(B/A)/d` by at most
`1/(dA) + C A^(β-1) log² B (2 + log(B/A))`. Only an upper bound is needed. -/
theorem window_le (c : ℕ → ℝ) {d C x₀ β A B : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hβ : β ≤ 1)
    (hθ : ∀ x, x₀ ≤ x → |theta c x - x / d| ≤ C * x ^ β * log x ^ 2)
    (hA : 2 ≤ A) (hA₀ : x₀ ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, dl k * c k ≤
      log (B / A) / d + 1 / (d * A) + C * A ^ (β - 1) * log B ^ 2 * (2 + log (B / A)) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  set K := C * A ^ (β - 1) * log B ^ 2 with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hC (rpow_nonneg hA0.le _)) (sq_nonneg _)
  -- the error term is at most `K t` on `[A, B]`
  have hE : ∀ t, A ≤ t → t ≤ B → C * t ^ β * log t ^ 2 ≤ K * t := by
    intro t hAt htB
    have ht0 : 0 < t := by linarith
    have h1 : t ^ β = t ^ (β - 1) * t := by
      rw [rpow_sub_one ht0.ne']; field_simp
    have h2 : t ^ (β - 1) ≤ A ^ (β - 1) := rpow_le_rpow_of_nonpos hA0 hAt (by linarith)
    have h3 : log t ^ 2 ≤ log B ^ 2 := by
      have : 0 ≤ log t := log_nonneg (by linarith)
      exact pow_le_pow_left₀ this (log_le_log ht0 htB) 2
    have h4 : C * t ^ (β - 1) * log t ^ 2 ≤ K := by
      have h5 := mul_le_mul h2 h3 (sq_nonneg _) (rpow_nonneg hA0.le _)
      calc C * t ^ (β - 1) * log t ^ 2 = C * (t ^ (β - 1) * log t ^ 2) := by ring
        _ ≤ C * (A ^ (β - 1) * log B ^ 2) := mul_le_mul_of_nonneg_left h5 hC
        _ = K := by rw [hK]; ring
    calc C * t ^ β * log t ^ 2 = (C * t ^ (β - 1) * log t ^ 2) * t := by rw [h1]; ring
      _ ≤ K * t := mul_le_mul_of_nonneg_right h4 ht0.le
  have hθu : ∀ t, A ≤ t → t ≤ B → theta c t ≤ t / d + K * t := by
    intro t hAt htB
    have := (abs_le.mp (hθ t (hA₀.trans hAt))).2
    linarith [hE t hAt htB]
  have hθl : A / d - K * A ≤ theta c A := by
    have := (abs_le.mp (hθ A hA₀)).1
    linarith [hE A le_rfl hAB]
  -- Abel summation
  have hderiv : ∀ t ∈ Icc A B, deriv dl t = (2 - t) / t ^ 3 := fun t ht =>
    (dl_hasDerivAt (show (0:ℝ) < t by linarith [ht.1]).ne').deriv
  have hcont : ContinuousOn (fun t : ℝ => (2 - t) / t ^ 3) (Icc A B) := by
    apply ContinuousOn.div (continuousOn_const.sub continuousOn_id) (continuousOn_id.pow 3)
    intro t ht
    exact pow_ne_zero 3 (show (0:ℝ) < t by linarith [ht.1]).ne'
  have hint : IntegrableOn (deriv dl) (Icc A B) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have hdiff : ∀ t ∈ Icc A B, DifferentiableAt ℝ dl t := fun t ht =>
    (dl_hasDerivAt (show (0:ℝ) < t by linarith [ht.1]).ne').differentiableAt
  have habel : ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, dl k * c k =
      dl B * theta c B - dl A * theta c A - ∫ t in Ioc A B, deriv dl t * theta c t :=
    sum_mul_eq_sub_sub_integral_mul c hA0.le hAB hdiff hint
  -- the integral term
  have hI : -(∫ t in Ioc A B, deriv dl t * theta c t) ≤ (1 / d + K) * log (B / A) := by
    have hint1 : IntegrableOn (fun t => deriv dl t * theta c t) (Ioc A B) :=
      (integrableOn_mul_sum_Icc c (m := 0) hA0.le hint).mono_set Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun t : ℝ => (1 / d + K) * t⁻¹) (Ioc A B) := by
      have : ContinuousOn (fun t : ℝ => (1 / d + K) * t⁻¹) (Icc A B) :=
        continuousOn_const.mul (continuousOn_inv₀.mono
          (fun t ht => (show (0:ℝ) < t by linarith [ht.1]).ne'))
      exact this.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← integral_neg]
    calc ∫ t in Ioc A B, -(deriv dl t * theta c t)
        ≤ ∫ t in Ioc A B, (1 / d + K) * t⁻¹ := by
          refine setIntegral_mono_on hint1.neg hint2 measurableSet_Ioc ?_
          intro t ht
          have hAt : A ≤ t := ht.1.le
          have htB : t ≤ B := ht.2
          have ht0 : 0 < t := by linarith
          have ht0' : t ≠ 0 := ht0.ne'
          have hd' : d ≠ 0 := hd.ne'
          rw [hderiv t ⟨hAt, htB⟩]
          have hw0 : 0 ≤ (t - 2) / t ^ 3 := div_nonneg (by linarith) (pow_pos ht0 3).le
          have hw1 : (t - 2) / t ^ 3 ≤ 1 / t ^ 2 := by
            rw [div_le_div_iff₀ (pow_pos ht0 3) (pow_pos ht0 2)]
            nlinarith [sq_nonneg t]
          have hpos : 0 ≤ t / d + K * t := add_nonneg (div_nonneg ht0.le hd.le) (mul_nonneg hK0 ht0.le)
          calc -((2 - t) / t ^ 3 * theta c t) = (t - 2) / t ^ 3 * theta c t := by ring
            _ ≤ (t - 2) / t ^ 3 * (t / d + K * t) :=
                mul_le_mul_of_nonneg_left (hθu t hAt htB) hw0
            _ ≤ 1 / t ^ 2 * (t / d + K * t) := mul_le_mul_of_nonneg_right hw1 hpos
            _ = (1 / d + K) * t⁻¹ := by field_simp
      _ = (1 / d + K) * log (B / A) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hAB,
            integral_inv_of_pos hA0 hB0]
  -- boundary terms
  have hdlB : 0 ≤ dl B := div_nonneg (by linarith) (pow_pos hB0 2).le
  have hdlA : 0 ≤ dl A := div_nonneg (by linarith) (pow_pos hA0 2).le
  have h1 : dl B * theta c B ≤ dl B * (B / d + K * B) :=
    mul_le_mul_of_nonneg_left (hθu B hAB le_rfl) hdlB
  have h2 : dl A * (A / d - K * A) ≤ dl A * theta c A := mul_le_mul_of_nonneg_left hθl hdlA
  have e : dl B * (B / d + K * B) - dl A * (A / d - K * A) =
      1 / (d * A) - 1 / (d * B) + K * (2 - 1 / A - 1 / B) := by
    unfold dl
    field_simp
    ring
  have hb1 : 0 < 1 / (d * B) := by positivity
  have hb2 : 0 ≤ K * (1 / A) := mul_nonneg hK0 (by positivity)
  have hb3 : 0 ≤ K * (1 / B) := mul_nonneg hK0 (by positivity)
  have hbd : dl B * theta c B - dl A * theta c A ≤ 1 / (d * A) + 2 * K := by
    calc dl B * theta c B - dl A * theta c A
        ≤ dl B * (B / d + K * B) - dl A * (A / d - K * A) := sub_le_sub h1 h2
      _ = 1 / (d * A) - 1 / (d * B) + K * (2 - 1 / A - 1 / B) := e
      _ ≤ 1 / (d * A) + 2 * K := by nlinarith [hb1, hb2, hb3]
  rw [habel]
  have hsplit : (1 / d + K) * log (B / A) = log (B / A) / d + K * log (B / A) := by ring
  nlinarith [hbd, hI, hsplit]

set_option maxRecDepth 20000 in
/-- The exponent step. If `β < reverseCut J`, every fixed multiple of the window error
is eventually below `c α b/m`, with `m = b^J`, `A₀ = b^(2J+98)`, `B₀ = b^(2J+102)`. -/
theorem exponent_step {J : ℕ} {β : ℝ} (hβ : β < reverseCut J) (L d C c α : ℝ)
    (hc : 0 < c) (hα : 0 < α) :
    ∀ᶠ x : ℝ in atTop,
      L / (d * x ^ (2*J+98)) +
        L * (C * (x ^ (2*J+98)) ^ (β - 1) * log (x ^ (2*J+102)) ^ 2) * (2 + 2 * log x)
        < c * α * (x / x ^ J) := by
  set γ : ℝ := (2*(J:ℝ)+98) * (β - 1) + J - 1 with hγ
  have hγ0 : γ < 0 := by
    have := (reverse_exponent J β).mpr hβ
    rw [hγ]; linarith
  set D : ℝ := L * C * (2*(J:ℝ)+102) ^ 2 with hD
  -- the normalized error tends to zero
  have t1 : Tendsto (fun x : ℝ => L / d / x ^ (J+99)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have tlog : ∀ r : ℝ, Tendsto (fun x : ℝ => x ^ γ * log x ^ r) atTop (𝓝 0) := by
    intro r
    have h := (isLittleO_log_rpow_rpow_atTop r (neg_pos.mpr hγ0)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [rpow_neg hx.le, div_inv_eq_mul, mul_comm]
  have hT : Tendsto (fun x : ℝ => L / d / x ^ (J+99) +
      D * (2 * (x ^ γ * log x ^ (2:ℝ)) + 2 * (x ^ γ * log x ^ (3:ℝ)))) atTop (𝓝 0) := by
    have := t1.add ((((tlog 2).const_mul 2).add ((tlog 3).const_mul 2)).const_mul D)
    simpa using this
  have hsmall := (tendsto_order.1 hT).2 (c * α) (mul_pos hc hα)
  filter_upwards [hsmall, eventually_gt_atTop (0:ℝ)] with x hx hx0
  have hx0' : x ≠ 0 := hx0.ne'
  have hxJ : 0 < x / x ^ J := div_pos hx0 (pow_pos hx0 J)
  -- the first term
  have hxx : x ^ (2*J+98) * x = x ^ (J+99) * x ^ J := by ring
  have k1 : L / (d * x ^ (2*J+98)) = L / d / x ^ (J+99) * (x / x ^ J) := by
    rw [div_mul_div_comm, ← hxx, mul_div_mul_right _ _ hx0', div_div]
  -- the second term
  have hpow : (x ^ (2*J+98)) ^ (β - 1) = x ^ γ * x / x ^ J := by
    have hcast : ((2*J+98 : ℕ) : ℝ) = 2*(J:ℝ)+98 := by norm_num
    have e1 : x ^ γ = x ^ ((2*(J:ℝ)+98) * (β - 1)) * x ^ J / x := by
      rw [hγ, show (2*(J:ℝ)+98) * (β - 1) + J - 1 = (2*(J:ℝ)+98) * (β - 1) + ((J:ℝ) - 1) by ring,
        rpow_add hx0, rpow_sub hx0, rpow_one, rpow_natCast, mul_div_assoc]
    rw [← rpow_natCast_mul hx0.le, hcast, e1]
    field_simp
  have hlog : log (x ^ (2*J+102)) = (2*(J:ℝ)+102) * log x := by
    rw [log_pow]; norm_num
  have hr2 : log x ^ (2:ℝ) = log x ^ 2 := rpow_two _
  have hr3 : log x ^ (3:ℝ) = log x ^ 3 := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
  have k2 : L * (C * (x ^ (2*J+98)) ^ (β - 1) * log (x ^ (2*J+102)) ^ 2) * (2 + 2 * log x) =
      D * (2 * (x ^ γ * log x ^ (2:ℝ)) + 2 * (x ^ γ * log x ^ (3:ℝ))) * (x / x ^ J) := by
    rw [hpow, hlog, hr2, hr3, hD]
    ring
  have hlt : (L / d / x ^ (J+99) +
      D * (2 * (x ^ γ * log x ^ (2:ℝ)) + 2 * (x ^ γ * log x ^ (3:ℝ)))) * (x / x ^ J)
      < c * α * (x / x ^ J) := mul_lt_mul_of_pos_right hx hxJ
  rw [add_mul, ← k1, ← k2] at hlt
  exact hlt


open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- A band in log coordinates. -/
noncomputable def logSet (B : Band) : Set ℝ := Real.exp ⁻¹' B.carrier

/-- The log shift that sends a prime `p` to the dilation scale `X`. -/
noncomputable def shift (X : ℝ) (p : Nat.Primes) : ℝ := Real.log p.val - Real.log X

theorem measurableSet_logSet (B : Band) : MeasurableSet (logSet B) :=
  B.isCompact.isClosed.measurableSet.preimage Real.continuous_exp.measurable

theorem logLength_nonneg (B : Band) : 0 ≤ B.logLength :=
  Finset.sum_nonneg fun i hi => sub_nonneg.mpr (Real.log_le_log (B.pos i hi) (B.lt i hi).le)

/-- The log image of a band has measure at most its log length. No disjointness is used. -/
theorem volume_logSet_le (B : Band) : volume (logSet B) ≤ ENNReal.ofReal B.logLength := by
  have hsub : logSet B ⊆ ⋃ i ∈ B.intervals, Icc (Real.log i.1) (Real.log i.2) := by
    intro v hv
    have hv' : Real.exp v ∈ B.carrier := hv
    obtain ⟨i, hi, h⟩ := B.mem_carrier.mp hv'
    refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
    have h1 := B.pos i hi
    constructor
    · rw [Real.log_le_iff_le_exp h1]; exact h.1
    · rw [Real.le_log_iff_exp_le (h1.trans (B.lt i hi))]; exact h.2
  calc volume (logSet B)
      ≤ volume (⋃ i ∈ B.intervals, Icc (Real.log i.1) (Real.log i.2)) := measure_mono hsub
    _ ≤ ∑ i ∈ B.intervals, volume (Icc (Real.log i.1) (Real.log i.2)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ i ∈ B.intervals, ENNReal.ofReal (Real.log i.2 - Real.log i.1) := by
        simp [Real.volume_Icc]
    _ = ENNReal.ofReal B.logLength := by
        rw [Band.logLength, ENNReal.ofReal_sum_of_nonneg]
        intro i hi
        exact sub_nonneg.mpr (Real.log_le_log (B.pos i hi) (B.lt i hi).le)

theorem volume_real_logSet_le (B : Band) : volume.real (logSet B) ≤ B.logLength := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (logLength_nonneg B) (volume_logSet_le B)

theorem logSet_subset {B : Band} {b : ℝ} (hb : 0 < b) (h : B.carrier ⊆ Icc (1 / b) b) :
    logSet B ⊆ Icc (-Real.log b) (Real.log b) := by
  intro v hv
  have hv' : Real.exp v ∈ B.carrier := hv
  have h' := h hv'
  constructor
  · have := Real.log_le_log (one_div_pos.mpr hb) h'.1
    rw [Real.log_exp, one_div, Real.log_inv] at this
    linarith
  · have := Real.log_le_log (Real.exp_pos v) h'.2
    rwa [Real.log_exp] at this

theorem integrableOn_shift_indicator {S T : Set ℝ} (hS : MeasurableSet S) (hT : volume T ≠ ⊤)
    (c a : ℝ) : IntegrableOn (fun u => a * S.indicator (1 : ℝ → ℝ) (u + c)) T := by
  have hm : MeasurableSet ((fun u => u + c) ⁻¹' S) := hS.preimage (measurable_id.add_const c)
  have h1 : IntegrableOn (((fun u => u + c) ⁻¹' S).indicator (fun _ => (1:ℝ))) T :=
    (integrableOn_const hT).indicator hm
  have e : (fun u => a * S.indicator (1 : ℝ → ℝ) (u + c)) =
      fun u => a * ((fun u => u + c) ⁻¹' S).indicator (fun _ => (1:ℝ)) u := by
    funext u
    congr 1
  rw [e]
  exact Integrable.const_mul h1 a

theorem integrableOn_indicator_mul {S T : Set ℝ} (hS : MeasurableSet S) (hT : volume T ≠ ⊤)
    (a : ℝ) : IntegrableOn (fun v => a * S.indicator (1 : ℝ → ℝ) v) T := by
  have h1 : IntegrableOn (S.indicator (fun _ => (1:ℝ))) T := (integrableOn_const hT).indicator hS
  exact Integrable.const_mul h1 a

/-- Translation: integrating a shifted indicator of `S` over `[a₁, a₂]` is the same as
integrating the indicator of the shifted window over `S`. -/
theorem shift_integral {S : Set ℝ} (hS : MeasurableSet S) {a₁ a₂ : ℝ} (h12 : a₁ ≤ a₂) (c : ℝ) :
    ∫ u in Icc a₁ a₂, S.indicator (1 : ℝ → ℝ) (u + c) =
      ∫ v in S, (Ico (a₁ + c) (a₂ + c)).indicator (1 : ℝ → ℝ) v := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h12,
    intervalIntegral.integral_comp_add_right (S.indicator (1 : ℝ → ℝ)) c,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo, setIntegral_indicator hS,
    setIntegral_indicator measurableSet_Ico, Set.inter_comm]

/-- **The averaging step.** If `M` is a lower bound for the band weight at every dilation
`e^u` with `u ∈ [a₁, a₂]`, and every window sum `X e^(v-a₂) < p ≤ X e^(v-a₁)` with
`|v| ≤ log b` is at most `U ≥ 0`, then `(a₂ - a₁) M ≤ V U`, where `V` bounds the
log-measure of the core. The number of intervals of the core never enters. -/
theorem average_le (core : Band) {b X V U M a₁ a₂ : ℝ} (P₀ : Finset Nat.Primes)
    (w : Nat.Primes → ℝ) (hb : 0 < b) (hX : 0 < X) (hcore : core.carrier ⊆ Icc (1 / b) b)
    (hV : volume.real (logSet core) ≤ V) (hU : 0 ≤ U) (h12 : a₁ ≤ a₂)
    (hP₀ : ∀ u ∈ Icc a₁ a₂, core.primes (Real.exp u / X) ⊆ P₀)
    (hwin : ∀ v ∈ Icc (-Real.log b) (Real.log b),
      ∑ p ∈ P₀, (if X * Real.exp (v - a₂) < (p.val : ℝ) ∧ (p.val : ℝ) ≤ X * Real.exp (v - a₁)
        then w p else 0) ≤ U)
    (hM : ∀ u ∈ Icc a₁ a₂, M ≤ core.weight (Real.exp u / X) w) :
    (a₂ - a₁) * M ≤ V * U := by
  classical
  have hSm : MeasurableSet (logSet core) := measurableSet_logSet core
  have hSb : logSet core ⊆ Icc (-Real.log b) (Real.log b) := logSet_subset hb hcore
  have hSfin : volume (logSet core) ≠ ⊤ := ((measure_mono hSb).trans_lt measure_Icc_lt_top).ne
  have hIfin : volume (Icc a₁ a₂) ≠ ⊤ := measure_Icc_lt_top.ne
  -- membership of a prime in the dilated core, in log coordinates
  have hmem : ∀ (u : ℝ) (p : Nat.Primes),
      p ∈ core.primes (Real.exp u / X) ↔ u + shift X p ∈ logSet core := by
    intro u p
    have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
    rw [Band.mem_primes]
    have e : Real.exp (u + shift X p) = Real.exp u / X * p.val := by
      rw [shift, Real.exp_add, Real.exp_sub, Real.exp_log hp, Real.exp_log hX]
      ring
    show _ ↔ Real.exp (u + shift X p) ∈ core.carrier
    rw [e]
  -- the band weight as a finite sum of shifted indicators
  have hA : ∀ u ∈ Icc a₁ a₂, core.weight (Real.exp u / X) w =
      ∑ p ∈ P₀, w p * (logSet core).indicator (1 : ℝ → ℝ) (u + shift X p) := by
    intro u hu
    rw [Band.weight, ← Finset.sum_subset (hP₀ u hu)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Set.indicator_of_mem ((hmem u p).mp hp)]
      simp
    · intro p _ hp
      rw [Set.indicator_of_notMem (fun h' => hp ((hmem u p).mpr h'))]
      simp
  -- each window sum, as a sum of indicators in `v`
  have hwinEq : ∀ v, ∑ p ∈ P₀, w p * (Ico (a₁ + shift X p) (a₂ + shift X p)).indicator
      (1 : ℝ → ℝ) v = ∑ p ∈ P₀, (if X * Real.exp (v - a₂) < (p.val : ℝ) ∧
        (p.val : ℝ) ≤ X * Real.exp (v - a₁) then w p else 0) := by
    intro v
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
    have e1 : a₁ + shift X p ≤ v ↔ (p.val : ℝ) ≤ X * Real.exp (v - a₁) := by
      rw [shift, show a₁ + (Real.log p.val - Real.log X) ≤ v ↔
          Real.log p.val ≤ v - a₁ + Real.log X by constructor <;> intro hh <;> linarith,
        Real.log_le_iff_le_exp hp, Real.exp_add, Real.exp_log hX, mul_comm]
    have e2 : v < a₂ + shift X p ↔ X * Real.exp (v - a₂) < (p.val : ℝ) := by
      rw [shift, show v < a₂ + (Real.log p.val - Real.log X) ↔
          v - a₂ + Real.log X < Real.log p.val by constructor <;> intro hh <;> linarith,
        Real.lt_log_iff_exp_lt hp, Real.exp_add, Real.exp_log hX, mul_comm]
    have hiff : v ∈ Ico (a₁ + shift X p) (a₂ + shift X p) ↔
        X * Real.exp (v - a₂) < (p.val : ℝ) ∧ (p.val : ℝ) ≤ X * Real.exp (v - a₁) := by
      rw [Set.mem_Ico, e1, e2, and_comm]
    by_cases hv : v ∈ Ico (a₁ + shift X p) (a₂ + shift X p)
    · rw [Set.indicator_of_mem hv, ite_eq_left (hiff.mp hv)]
      simp
    · rw [Set.indicator_of_notMem hv, ite_eq_right (fun h' => hv (hiff.mpr h'))]
      simp
  have hint1 : ∀ p ∈ P₀, Integrable
      (fun u => w p * (logSet core).indicator (1 : ℝ → ℝ) (u + shift X p))
      (volume.restrict (Icc a₁ a₂)) :=
    fun p _ => integrableOn_shift_indicator hSm hIfin (shift X p) (w p)
  have hint2 : ∀ p ∈ P₀, Integrable
      (fun v => w p * (Ico (a₁ + shift X p) (a₂ + shift X p)).indicator (1 : ℝ → ℝ) v)
      (volume.restrict (logSet core)) :=
    fun p _ => integrableOn_indicator_mul measurableSet_Ico hSfin (w p)
  have hint0' : IntegrableOn (fun u => ∑ p ∈ P₀, w p * (logSet core).indicator (1 : ℝ → ℝ)
      (u + shift X p)) (Icc a₁ a₂) := integrable_finsetSum P₀ hint1
  have hint0 : IntegrableOn (fun u => core.weight (Real.exp u / X) w) (Icc a₁ a₂) :=
    hint0'.congr_fun (fun u hu => (hA u hu).symm) measurableSet_Icc
  -- lower bound from the hypothesis on every dilation
  have hlow : (a₂ - a₁) * M ≤ ∫ u in Icc a₁ a₂, core.weight (Real.exp u / X) w := by
    have := setIntegral_mono_on (integrableOn_const hIfin) hint0 measurableSet_Icc hM
    rw [setIntegral_const, volume_real_Icc, smul_eq_mul, max_eq_left (by linarith)] at this
    exact this
  -- upper bound by Fubini over the core
  have hup : ∫ u in Icc a₁ a₂, core.weight (Real.exp u / X) w ≤ V * U := by
    calc ∫ u in Icc a₁ a₂, core.weight (Real.exp u / X) w
        = ∫ u in Icc a₁ a₂, ∑ p ∈ P₀, w p * (logSet core).indicator (1 : ℝ → ℝ)
            (u + shift X p) := setIntegral_congr_fun measurableSet_Icc hA
      _ = ∑ p ∈ P₀, ∫ u in Icc a₁ a₂, w p * (logSet core).indicator (1 : ℝ → ℝ)
            (u + shift X p) := integral_finsetSum P₀ hint1
      _ = ∑ p ∈ P₀, ∫ v in logSet core, w p * (Ico (a₁ + shift X p)
            (a₂ + shift X p)).indicator (1 : ℝ → ℝ) v := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [integral_const_mul, integral_const_mul, shift_integral hSm h12]
      _ = ∫ v in logSet core, ∑ p ∈ P₀, w p * (Ico (a₁ + shift X p)
            (a₂ + shift X p)).indicator (1 : ℝ → ℝ) v := (integral_finsetSum P₀ hint2).symm
      _ ≤ ∫ v in logSet core, U := by
          refine setIntegral_mono_on (integrable_finsetSum P₀ hint2) (integrableOn_const hSfin)
            hSm ?_
          intro v hv
          rw [hwinEq v]
          exact hwin v (hSb hv)
      _ = volume.real (logSet core) * U := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ V * U := mul_le_mul_of_nonneg_right hV hU
  linarith


section Guard
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis.Primes GreenGrid.Direct
open FieldTarget.PrimePairs.AxisSparse

variable {K : Type} [Field K] [NumberField K]

/-- `c_g(k) = mass g k · log k` at a prime `k` and `0` elsewhere, so that
`theta (frobCoeff g) x = ∑_{p ≤ x} mass g p log p`. -/
noncomputable def frobCoeff (g : Gal(K/ℚ)) (k : ℕ) : ℝ :=
  if h : k.Prime then mass g ⟨k, h⟩ * Real.log k else 0

/-- Chebotarev with an error term, for one Frobenius element. -/
def ClassBound (K : Type) [Field K] [NumberField K] (g : Gal(K/ℚ)) (β : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    |theta (frobCoeff g) x - x / (Module.finrank ℚ K : ℝ)| ≤ C * x ^ β * Real.log x ^ 2

/-- A window sum over OpenAI's prime weights is a sum over `ℕ` of `dl k · c_g(k)`. -/
theorem window_sum_eq (g : Gal(K/ℚ)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {N : ℕ}
    (hBN : ⌊B⌋₊ ≤ N) :
    ∑ p ∈ (Finset.range (N+1)).subtype Nat.Prime,
      (if A < (p.val : ℝ) ∧ (p.val : ℝ) ≤ B then primeWeight g p else 0) =
    ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, dl k * frobCoeff g k := by
  classical
  let f : ℕ → ℝ := fun k => if h : k.Prime then
    (if A < (k : ℝ) ∧ (k : ℝ) ≤ B then primeWeight g ⟨k, h⟩ else 0) else 0
  have lhs : ∑ p ∈ (Finset.range (N+1)).subtype Nat.Prime,
      (if A < (p.val : ℝ) ∧ (p.val : ℝ) ≤ B then primeWeight g p else 0) =
      ∑ k ∈ Finset.range (N+1), f k := by
    calc ∑ p ∈ (Finset.range (N+1)).subtype Nat.Prime,
          (if A < (p.val : ℝ) ∧ (p.val : ℝ) ≤ B then primeWeight g p else 0)
        = ∑ p ∈ (Finset.range (N+1)).subtype Nat.Prime, f p.val := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [f, dif_pos p.prop]
      _ = ∑ k ∈ (Finset.range (N+1)).filter Nat.Prime, f k :=
          Finset.sum_subtype_eq_sum_filter f
      _ = ∑ k ∈ Finset.range (N+1), f k := by
          refine Finset.sum_filter_of_ne fun k _ hk => ?_
          by_contra hp
          exact hk (by simp only [f, dif_neg hp])
  have rhs : ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, dl k * frobCoeff g k =
      ∑ k ∈ Finset.range (N+1), f k := by
    have hsub : Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ ⊆ Finset.range (N+1) := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      rw [Finset.mem_range]
      omega
    calc ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, dl k * frobCoeff g k
        = ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_Ioc] at hk
          have h1 : A < (k : ℝ) := (Nat.floor_lt hA).mp hk.1
          have h2 : (k : ℝ) ≤ B := (Nat.le_floor_iff hB).mp hk.2
          by_cases hp : k.Prime
          · simp only [f, frobCoeff, dif_pos hp, if_pos (And.intro h1 h2), primeWeight, dLog, dl]
            ring
          · simp only [f, frobCoeff, dif_neg hp, mul_zero]
      _ = ∑ k ∈ Finset.range (N+1), f k := by
          refine Finset.sum_subset hsub fun k _ hk => ?_
          have hn : ¬ (A < (k : ℝ) ∧ (k : ℝ) ≤ B) := fun h =>
            hk (Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hA).mpr h.1, Nat.le_floor h.2⟩)
          by_cases hp : k.Prime
          · simp only [f, dif_pos hp, if_neg hn]
          · simp only [f, dif_neg hp]
  rw [lhs, rhs]

set_option maxRecDepth 20000 in
/-- **One Frobenius element.** Under a class bound with `β < reverseCut J`, the guard
fails at every late scale, for any base `q ≥ 2` and margin `α > 0`. -/
theorem fails_late (P : ScaleParams) {q : ℕ} (hq : 2 ≤ q) {α : ℝ} (hα : 0 < α)
    (g : Gal(K/ℚ)) {β : ℝ} (hβ : β < reverseCut P.J) (hg : ClassBound K g⁻¹ β) :
    ∃ N : ℝ, ∀ s : Scale q P, N ≤ (s.b : ℝ) →
      ¬ ∀ t ∈ s.H.carrier, base K q + α * edge s ≤ reading s g t := by
  classical
  obtain ⟨C, x₀, hθ⟩ := hg
  have hd : (0:ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hC' : 0 ≤ max C 0 := le_max_right _ _
  have hθ' : ∀ x : ℝ, max x₀ 1 ≤ x →
      |theta (frobCoeff g⁻¹) x - x / (Module.finrank ℚ K : ℝ)| ≤
        max C 0 * x ^ β * Real.log x ^ 2 := by
    intro x hx
    have hx1 : 0 < x := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hx)
    refine (hθ x (le_trans (le_max_left _ _) hx)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hx1.le _)) (sq_nonneg _)
  have hJ : (100000:ℝ) ≤ P.J := by exact_mod_cast P.J_large
  have hβ1 : β ≤ 1 := by
    have h25 : (25:ℝ) / ((P.J:ℝ) + 49) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    unfold reverseCut at hβ
    linarith
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (exponent_step hβ (Real.log q) (Module.finrank ℚ K : ℝ) (max C 0) P.c α P.c_pos hα)
  refine ⟨max N₁ (max 2 (max x₀ 1)), fun s hs hall => ?_⟩
  -- the scale in real form
  have hb2 : (2:ℝ) ≤ s.b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hbN₁ : N₁ ≤ (s.b:ℝ) := le_trans (le_max_left _ _) hs
  have hbx₀ : max x₀ 1 ≤ (s.b:ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hm : (s.m : ℝ) = (s.b : ℝ) ^ P.J := by rw [s.m_eq]; push_cast; ring
  have hX : s.X = (s.b : ℝ) ^ (2*P.J+100) := by rw [s.X_eq, hm]; ring
  have hXpos : 0 < s.X := s.X_pos
  have hedge : edge s = (s.b : ℝ) / (s.b : ℝ) ^ P.J := by rw [edge, hm]
  have hHsub' := s.regH.subset
  have hcore' := s.regL.core_subset.trans s.regL.subset
  have hLsub' := s.regL.subset
  -- one interval of H
  obtain ⟨i, hi⟩ : s.H.intervals.Nonempty := by
    have hm1 : (1:ℝ) < s.m := by
      have := s.m_ge
      exact_mod_cast (show 1 < s.m by omega)
    have h0 : (0:ℝ) < s.H.card :=
      lt_of_lt_of_le (mul_pos P.c_pos (Real.log_pos hm1)) s.regH.le_card
    exact Finset.card_pos.mp (by exact_mod_cast h0)
  have hi1 : 0 < i.1 := s.H.pos i hi
  have hi12 : i.1 < i.2 := s.H.lt i hi
  have hIH : Icc i.1 i.2 ⊆ s.H.carrier := fun t ht => s.H.mem_carrier.mpr ⟨i, hi, ht⟩
  have hℓ : P.c ≤ Real.log i.2 - Real.log i.1 := s.regH.length i hi
  generalize hx : (s.b : ℝ) = x at hb2 hbN₁ hbx₀ hm hX hedge hHsub' hcore' hLsub'
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hi1x : 1 / x ≤ i.1 := (hHsub' (hIH ⟨le_rfl, hi12.le⟩)).1
  have hi2x : i.2 ≤ x := (hHsub' (hIH ⟨hi12.le, le_rfl⟩)).2
  have ha1 : -Real.log x ≤ Real.log i.1 := by
    have := Real.log_le_log (one_div_pos.mpr hx0) hi1x
    rwa [one_div, Real.log_inv] at this
  have ha2 : Real.log i.2 ≤ Real.log x := Real.log_le_log (hi1.trans hi12) hi2x
  have h12 : Real.log i.1 ≤ Real.log i.2 := by linarith [P.c_pos]
  -- the core has log measure at most `log q`
  have hVL : volume.real (logSet s.core) ≤ Real.log q := by
    have hsub : logSet s.core ⊆ logSet s.L := fun v hv => s.regL.core_subset hv
    have hLfin : volume (logSet s.L) ≠ ⊤ :=
      ((measure_mono (logSet_subset hx0 hLsub')).trans_lt measure_Icc_lt_top).ne
    calc volume.real (logSet s.core) ≤ volume.real (logSet s.L) := measureReal_mono hsub hLfin
      _ ≤ s.L.logLength := volume_real_logSet_le s.L
      _ = Real.log q := s.regL.fundamental.length
  -- every prime that the dilated core can see is at most `X b²`
  have hP₀ : ∀ u ∈ Icc (Real.log i.1) (Real.log i.2),
      s.core.primes (Real.exp u / s.X) ⊆
        (Finset.range (⌊s.X * x ^ 2⌋₊ + 1)).subtype Nat.Prime := by
    intro u hu p hp
    rw [Band.mem_primes] at hp
    have h1 := (hcore' hp).2
    have heu : 1 / x ≤ Real.exp u := by
      calc 1 / x ≤ i.1 := hi1x
        _ = Real.exp (Real.log i.1) := (Real.exp_log hi1).symm
        _ ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
    have hp0 : (0:ℝ) ≤ (p.val : ℝ) := Nat.cast_nonneg _
    have h3 : Real.exp u * (p.val : ℝ) ≤ x * s.X := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hXpos] at h1
      linarith
    have h4 : 1 / x * (p.val : ℝ) ≤ x * s.X :=
      le_trans (mul_le_mul_of_nonneg_right heu hp0) h3
    have h5 : x * (1 / x * (p.val : ℝ)) = (p.val : ℝ) := by field_simp
    have h6 := mul_le_mul_of_nonneg_left h4 hx0.le
    rw [h5] at h6
    have h7 : (p.val : ℝ) ≤ s.X * x ^ 2 := by
      calc (p.val : ℝ) ≤ x * (x * s.X) := h6
        _ = s.X * x ^ 2 := by ring
    exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h7)))
  -- the window bound
  have hexp2 : Real.exp (2 * Real.log x) = x ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hx0]; ring
  have hA₀pos : 0 < x ^ (2*P.J+98) := pow_pos hx0 _
  have hwin : ∀ v ∈ Icc (-Real.log x) (Real.log x),
      ∑ p ∈ (Finset.range (⌊s.X * x ^ 2⌋₊ + 1)).subtype Nat.Prime,
        (if s.X * Real.exp (v - Real.log i.2) < (p.val : ℝ) ∧
            (p.val : ℝ) ≤ s.X * Real.exp (v - Real.log i.1) then primeWeight g⁻¹ p else 0) ≤
      (Real.log i.2 - Real.log i.1) / (Module.finrank ℚ K : ℝ) +
        1 / ((Module.finrank ℚ K : ℝ) * x ^ (2*P.J+98)) +
        max C 0 * (x ^ (2*P.J+98)) ^ (β - 1) * Real.log (x ^ (2*P.J+102)) ^ 2 *
          (2 + (Real.log i.2 - Real.log i.1)) := by
    intro v hv
    have hApos : 0 < s.X * Real.exp (v - Real.log i.2) := mul_pos hXpos (Real.exp_pos _)
    have hAB : s.X * Real.exp (v - Real.log i.2) ≤ s.X * Real.exp (v - Real.log i.1) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hXpos.le
    have hA₀A : x ^ (2*P.J+98) ≤ s.X * Real.exp (v - Real.log i.2) := by
      have h1 : Real.exp (-(2 * Real.log x)) ≤ Real.exp (v - Real.log i.2) :=
        Real.exp_le_exp.mpr (by linarith [hv.1])
      have h2 : s.X * Real.exp (-(2 * Real.log x)) = x ^ (2*P.J+98) := by
        rw [Real.exp_neg, hexp2, hX]
        field_simp
        ring
      calc x ^ (2*P.J+98) = s.X * Real.exp (-(2 * Real.log x)) := h2.symm
        _ ≤ s.X * Real.exp (v - Real.log i.2) := mul_le_mul_of_nonneg_left h1 hXpos.le
    have hBX : s.X * Real.exp (v - Real.log i.1) ≤ s.X * x ^ 2 := by
      rw [← hexp2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hv.2])) hXpos.le
    have hBB₀ : s.X * Real.exp (v - Real.log i.1) ≤ x ^ (2*P.J+102) := by
      calc s.X * Real.exp (v - Real.log i.1) ≤ s.X * x ^ 2 := hBX
        _ = x ^ (2*P.J+102) := by rw [hX]; ring
    have hBA : s.X * Real.exp (v - Real.log i.1) / (s.X * Real.exp (v - Real.log i.2)) =
        Real.exp (Real.log i.2 - Real.log i.1) := by
      rw [mul_div_mul_left _ _ hXpos.ne', ← Real.exp_sub]
      congr 1
      ring
    have hBN : ⌊s.X * Real.exp (v - Real.log i.1)⌋₊ ≤ ⌊s.X * x ^ 2⌋₊ := Nat.floor_mono hBX
    rw [window_sum_eq g⁻¹ hApos.le (hApos.le.trans hAB) hBN]
    have hxA : x ≤ x ^ (2*P.J+98) := le_self_pow₀ hx1 (by omega)
    have hA2 : 2 ≤ s.X * Real.exp (v - Real.log i.1 - (Real.log i.2 - Real.log i.1)) := by
      rw [show v - Real.log i.1 - (Real.log i.2 - Real.log i.1) = v - Real.log i.2 by ring]
      linarith
    have hw := window_le (frobCoeff g⁻¹) hd hC' hβ1 hθ'
      (show 2 ≤ s.X * Real.exp (v - Real.log i.2) by linarith)
      (show max x₀ 1 ≤ s.X * Real.exp (v - Real.log i.2) by linarith) hAB
    rw [hBA, Real.log_exp] at hw
    refine hw.trans ?_
    -- compare the window error with its value at the extreme window
    have hlogB0 : 0 ≤ Real.log (s.X * Real.exp (v - Real.log i.1)) :=
      Real.log_nonneg (by linarith)
    have hlogB : Real.log (s.X * Real.exp (v - Real.log i.1)) ≤ Real.log (x ^ (2*P.J+102)) :=
      Real.log_le_log (by linarith) hBB₀
    have hpowA : (s.X * Real.exp (v - Real.log i.2)) ^ (β - 1) ≤ (x ^ (2*P.J+98)) ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos hA₀pos hA₀A (by linarith)
    have hsq : Real.log (s.X * Real.exp (v - Real.log i.1)) ^ 2 ≤
        Real.log (x ^ (2*P.J+102)) ^ 2 := pow_le_pow_left₀ hlogB0 hlogB 2
    have hK : max C 0 * (s.X * Real.exp (v - Real.log i.2)) ^ (β - 1) *
          Real.log (s.X * Real.exp (v - Real.log i.1)) ^ 2 ≤
        max C 0 * (x ^ (2*P.J+98)) ^ (β - 1) * Real.log (x ^ (2*P.J+102)) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpowA hC') hsq (sq_nonneg _)
        (mul_nonneg hC' (rpow_nonneg hA₀pos.le _))
    have hK2 := mul_le_mul_of_nonneg_right hK
      (show (0:ℝ) ≤ 2 + (Real.log i.2 - Real.log i.1) by linarith)
    have hinv : 1 / ((Module.finrank ℚ K : ℝ) * (s.X * Real.exp (v - Real.log i.2))) ≤
        1 / ((Module.finrank ℚ K : ℝ) * x ^ (2*P.J+98)) :=
      one_div_le_one_div_of_le (mul_pos hd hA₀pos) (mul_le_mul_of_nonneg_left hA₀A hd.le)
    linarith
  -- the guard's lower bound on every dilation of the chosen interval
  have hM : ∀ u ∈ Icc (Real.log i.1) (Real.log i.2),
      base K q + α * edge s ≤ s.core.weight (Real.exp u / s.X) (primeWeight g⁻¹) := by
    intro u hu
    have ht : Real.exp u ∈ s.H.carrier := hIH ⟨by
        calc i.1 = Real.exp (Real.log i.1) := (Real.exp_log hi1).symm
          _ ≤ Real.exp u := Real.exp_le_exp.mpr hu.1,
      by calc Real.exp u ≤ Real.exp (Real.log i.2) := Real.exp_le_exp.mpr hu.2
          _ = i.2 := Real.exp_log (hi1.trans hi12)⟩
    exact hall _ ht
  have hU0 : 0 ≤ (Real.log i.2 - Real.log i.1) / (Module.finrank ℚ K : ℝ) +
      1 / ((Module.finrank ℚ K : ℝ) * x ^ (2*P.J+98)) +
      max C 0 * (x ^ (2*P.J+98)) ^ (β - 1) * Real.log (x ^ (2*P.J+102)) ^ 2 *
        (2 + (Real.log i.2 - Real.log i.1)) := by
    have := sq_nonneg (Real.log (x ^ (2*P.J+102)))
    have := rpow_nonneg hA₀pos.le (β - 1)
    have : 0 ≤ (Real.log i.2 - Real.log i.1) / (Module.finrank ℚ K : ℝ) :=
      div_nonneg (by linarith) hd.le
    have : 0 ≤ 1 / ((Module.finrank ℚ K : ℝ) * x ^ (2*P.J+98)) := by positivity
    have : 0 ≤ max C 0 * (x ^ (2*P.J+98)) ^ (β - 1) * Real.log (x ^ (2*P.J+102)) ^ 2 *
        (2 + (Real.log i.2 - Real.log i.1)) := by
      apply mul_nonneg
      · apply mul_nonneg (mul_nonneg hC' (rpow_nonneg hA₀pos.le _)) (sq_nonneg _)
      · linarith
    linarith
  have havg := average_le s.core ((Finset.range (⌊s.X * x ^ 2⌋₊ + 1)).subtype Nat.Prime)
    (primeWeight g⁻¹) hx0 hXpos hcore' hVL hU0 h12 hP₀ hwin hM
  -- compare with the exponent step at `x`
  have hstep := hN₁ x hbN₁
  have hbase : base K q = Real.log q / (Module.finrank ℚ K : ℝ) := rfl
  rw [hedge, hbase] at havg
  have he : 0 < x / x ^ P.J := div_pos hx0 (pow_pos hx0 _)
  have hK₀ : 0 ≤ max C 0 * (x ^ (2*P.J+98)) ^ (β - 1) * Real.log (x ^ (2*P.J+102)) ^ 2 :=
    mul_nonneg (mul_nonneg hC' (rpow_nonneg hA₀pos.le _)) (sq_nonneg _)
  have s1 : P.c * (α * (x / x ^ P.J)) ≤ (Real.log i.2 - Real.log i.1) * (α * (x / x ^ P.J)) :=
    mul_le_mul_of_nonneg_right hℓ (mul_pos hα he).le
  have s2 : Real.log q * (max C 0 * (x ^ (2*P.J+98)) ^ (β - 1) *
        Real.log (x ^ (2*P.J+102)) ^ 2) * (2 + (Real.log i.2 - Real.log i.1)) ≤
      Real.log q * (max C 0 * (x ^ (2*P.J+98)) ^ (β - 1) *
        Real.log (x ^ (2*P.J+102)) ^ 2) * (2 + 2 * Real.log x) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hL.le hK₀)
  have key : (Real.log i.2 - Real.log i.1) * (Real.log q / (Module.finrank ℚ K : ℝ) +
        α * (x / x ^ P.J)) -
      Real.log q * ((Real.log i.2 - Real.log i.1) / (Module.finrank ℚ K : ℝ) +
        1 / ((Module.finrank ℚ K : ℝ) * x ^ (2*P.J+98)) +
        max C 0 * (x ^ (2*P.J+98)) ^ (β - 1) * Real.log (x ^ (2*P.J+102)) ^ 2 *
          (2 + (Real.log i.2 - Real.log i.1))) =
      (Real.log i.2 - Real.log i.1) * (α * (x / x ^ P.J)) -
        (Real.log q / ((Module.finrank ℚ K : ℝ) * x ^ (2*P.J+98)) +
          Real.log q * (max C 0 * (x ^ (2*P.J+98)) ^ (β - 1) *
            Real.log (x ^ (2*P.J+102)) ^ 2) * (2 + (Real.log i.2 - Real.log i.1))) := by
    ring
  have s3 : P.c * α * (x / x ^ P.J) = P.c * (α * (x / x ^ P.J)) := by ring
  linarith

/-- Every late power fails the guard, for every tested element. -/
theorem eventually_fails (P : ScaleParams) {q : ℕ} (hq : 2 ≤ q) {α : ℝ} (hα : 0 < α) {β : ℝ}
    (hβ : β < reverseCut P.J) {use : Gal(K/ℚ) → Prop}
    (h : ∀ g, use g → ClassBound K g⁻¹ β) :
    ∀ᶠ k : ℕ in atTop, ∀ s : Scale q P, s.b = q ^ k → ∀ g, use g →
      ¬ ∀ t ∈ s.H.carrier, base K q + α * edge s ≤ reading s g t := by
  have hq1 : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hper : ∀ g : Gal(K/ℚ), ∀ᶠ k : ℕ in atTop, ∀ s : Scale q P, s.b = q ^ k → use g →
      ¬ ∀ t ∈ s.H.carrier, base K q + α * edge s ≤ reading s g t := by
    intro g
    by_cases hg : use g
    · obtain ⟨N, hN⟩ := fails_late P hq hα g hβ (h g hg)
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq1).eventually_ge_atTop N] with k hk
      intro s hs _
      exact hN s (by rw [hs]; push_cast; exact hk)
    · exact Filter.Eventually.of_forall fun k s _ hg' => absurd hg' hg
  filter_upwards [Filter.eventually_all.2 hper] with k hk s hs g hg
  exact hk g s hs hg

/-- The guard along every base `q ≥ 2`, for every margin `α > 0`. -/
theorem along_of_class_bounds (P : ScaleParams) {q : ℕ} (hq : 2 ≤ q) {α : ℝ} (hα : 0 < α)
    {β : ℝ} (hβ : β < reverseCut P.J) {use : Gal(K/ℚ) → Prop}
    (h : ∀ g, use g → ClassBound K g⁻¹ β) :
    Along q P (fun s => ∀ g, use g →
      ¬ ∀ t ∈ s.H.carrier, base K q + α * edge s ≤ reading s g t) :=
  (eventually_fails P hq hα hβ h).frequently

/-- **Theorem R.** A class bound with exponent below `1/2 + 25/(J+49)` for every tested
element gives OpenAI's margin guard at `J`. -/
theorem margin_of_class_bounds {J : ℕ} {β : ℝ} (hβ : β < reverseCut J)
    {use : Gal(K/ℚ) → Prop} (h : ∀ g, use g → ClassBound K g⁻¹ β) : MarginGuard K J use := by
  intro P hP
  subst hP
  exact ⟨2, one_lt_two, 1/2, by norm_num, by norm_num,
    along_of_class_bounds P le_rfl (by norm_num) hβ h⟩

end Guard

section Split
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis.Primes GreenGrid.Direct

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- At the identity, `θ_1` is the project's split-prime prefix divided by `d`.
OpenAI's `mass_one` and the project's `splits_iff` give `mass 1 p = [p splits]`
at every prime, ramified or not. -/
theorem split_prefix_eq (x : ℝ) :
    FieldTarget.PrimePairs.SplitPrefix.mass K ⌊x⌋₊ =
      (Module.finrank ℚ K : ℝ) * LadderReverse.theta (frobCoeff (1 : Gal(K/ℚ))) x := by
  classical
  rw [FieldTarget.PrimePairs.SplitPrefix.mass, LadderReverse.theta]
  congr 1
  have hIcc : Finset.Icc 0 ⌊x⌋₊ = Finset.range (⌊x⌋₊ + 1) := by
    ext k
    simp
  rw [hIcc, Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold frobCoeff
  by_cases hk : k.Prime
  · rw [dif_pos hk, OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass_one K ⟨k, hk⟩]
    by_cases hs : FieldTarget.rationalPrimeSplitsCompletely K k
    · have h1 : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Splits K ⟨k, hk⟩ :=
        (FieldTarget.PrimePairs.RelativeSelector.splits_iff ⟨k, hk⟩).mpr hs
      simp [h1, hk, hs]
    · have h1 : ¬ OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Splits K ⟨k, hk⟩ :=
        fun h => hs ((FieldTarget.PrimePairs.RelativeSelector.splits_iff ⟨k, hk⟩).mp h)
      simp [h1, hk, hs]
  · simp [hk]

/-- The split-prime prefix bound of `GreenGrid.mass_bound` is the class bound at the
identity. -/
theorem classBound_one {t : ℝ} (ht : 0 ≤ t)
    (hS : ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m →
      |FieldTarget.PrimePairs.SplitPrefix.mass K m - m| ≤ C * (m : ℝ) ^ t) :
    ClassBound K 1 t := by
  obtain ⟨C, hC, hm⟩ := hS
  have hd : (0:ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨(C + 1) / (Module.finrank ℚ K : ℝ), 3, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hm1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0.le
  have hfl' : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one x
  have hbound := hm ⌊x⌋₊ hm1
  have hpow : ((⌊x⌋₊ : ℕ) : ℝ) ^ t ≤ x ^ t := Real.rpow_le_rpow (Nat.cast_nonneg _) hfl ht
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have hlog2 : 1 ≤ Real.log x ^ 2 := by nlinarith
  have hxt : 1 ≤ x ^ t := Real.one_le_rpow (by linarith) ht
  have key : LadderReverse.theta (frobCoeff (1 : Gal(K/ℚ))) x - x / (Module.finrank ℚ K : ℝ) =
      (FieldTarget.PrimePairs.SplitPrefix.mass K ⌊x⌋₊ - x) / (Module.finrank ℚ K : ℝ) := by
    rw [split_prefix_eq x]
    field_simp
  rw [key, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have h2 : |((⌊x⌋₊ : ℕ) : ℝ) - x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have h3 := abs_sub_le (FieldTarget.PrimePairs.SplitPrefix.mass K ⌊x⌋₊) ((⌊x⌋₊ : ℕ) : ℝ) x
  have h4 := mul_le_mul_of_nonneg_left hpow hC
  have e1 : x ^ t ≤ x ^ t * Real.log x ^ 2 := le_mul_of_one_le_right (by linarith) hlog2
  have e2 : C * x ^ t ≤ C * (x ^ t * Real.log x ^ 2) := mul_le_mul_of_nonneg_left e1 hC
  have e3 : (C + 1) / (Module.finrank ℚ K : ℝ) * x ^ t * Real.log x ^ 2 *
      (Module.finrank ℚ K : ℝ) = C * (x ^ t * Real.log x ^ 2) + x ^ t * Real.log x ^ 2 := by
    field_simp
  rw [e3]
  linarith

/-- **The split class from a zero-free half-plane.** If the pole-removed Dedekind
continuation has no zeros on `Re z > β`, with `1/2 ≤ β < reverseCut J`, the guard holds at
the identity. The analytic input is the project's own `GreenGrid.mass_bound` (a contour
shift) with `FieldPolynomial.growth` (vertical growth). -/
theorem split_guard_of_zero_free {J : ℕ} {β : ℝ} (hβ : 1/2 ≤ β) (hβJ : β < reverseCut J)
    {g : ℂ → ℂ} (hg : OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation K g)
    (nz : ∀ ⦃z : ℂ⦄, β < z.re → g z ≠ 0) :
    MarginGuard K J (fun h => h = 1) := by
  by_cases hJ : J < 100000
  · intro P hP
    exact absurd P.J_large (by omega)
  · replace hJ : 100000 ≤ J := Nat.le_of_not_lt hJ
    have hcut : reverseCut J < 1 := by
      unfold reverseCut
      have hJ' : (100000:ℝ) ≤ J := by exact_mod_cast hJ
      have : (25:ℝ) / ((J:ℝ) + 49) < 1/2 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith
    have hβt : β < (β + reverseCut J) / 2 := by linarith
    have htJ : (β + reverseCut J) / 2 < reverseCut J := by linarith
    have hS := GreenGrid.mass_bound hβ (by linarith) nz hg
      (FieldTarget.PrimePairs.FieldPolynomial.growth hg) hβt (by linarith)
    refine margin_of_class_bounds htJ fun h hh => ?_
    subst hh
    rw [inv_one]
    exact classBound_one (by linarith) hS

/-- The rational guard of `margin_clear` from a zero-free half-plane of the
pole-removed Riemann zeta continuation. -/
theorem rational_guard_of_zero_free {J : ℕ} {β : ℝ} (hβ : 1/2 ≤ β) (hβJ : β < reverseCut J)
    {g : ℂ → ℂ} (hg : OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation ℚ g)
    (nz : ∀ ⦃z : ℂ⦄, β < z.re → g z ≠ 0) :
    MarginGuard ℚ J (fun h => h = 1) :=
  split_guard_of_zero_free hβ hβJ hg nz

end Split

#print axioms window_le
#print axioms average_le
#print axioms exponent_step
#print axioms fails_late
#print axioms margin_of_class_bounds
#print axioms split_prefix_eq
#print axioms classBound_one
#print axioms split_guard_of_zero_free
#print axioms rational_guard_of_zero_free

/-! ## Route B bridge (25 December 2026, independent-erh-master)

`NoDerivedExcess` below is a verbatim copy of
`FieldTarget.PrimePairs.CommutatorComparison.NoDerivedExcess`
(revision-work 2ff8ef7e, `source/CommutatorComparison.lean:20`), stated for a field type.
The theorem shows that class bounds at every exponent above `1/2`, for the nonidentity
elements of the derived subgroup only, give it with the single prime `q = 2`. -/
section RouteB
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis.Primes GreenGrid.Direct

variable {K : Type} [Field K] [NumberField K]

def NoDerivedExcess (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ q : ℕ, q.Prime ∧ ∀ g ∈ commutator Gal(K/ℚ), g ≠ 1 → ∀ P : ScaleParams,
    ∀ᶠ s in Scale.large q P, ¬ s.Excess g

theorem noDerivedExcess_of_classBounds
    (h : ∀ ε : ℝ, 0 < ε → ∀ g ∈ commutator Gal(K/ℚ), g ≠ 1 → ClassBound K g⁻¹ (1/2 + ε)) :
    NoDerivedExcess K := by
  refine ⟨2, Nat.prime_two, fun g hg hne P => ?_⟩
  have hc : (0:ℝ) < 25 / ((P.J:ℝ) + 49) := by positivity
  have hβ : 1/2 + 25 / ((P.J:ℝ) + 49) / 2 < reverseCut P.J := by
    unfold reverseCut; linarith
  obtain ⟨N, hN⟩ := fails_late P le_rfl one_pos g hβ (h _ (by positivity) g hg hne)
  have hev : ∀ᶠ s in Scale.large 2 P, N ≤ (s.b : ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop N).comap _
  filter_upwards [hev] with s hs hex
  refine hN s hs fun t ht => ?_
  have := hex t ht
  rw [one_mul]
  exact this

end RouteB

#print axioms noDerivedExcess_of_classBounds

end LadderReverse

/-! ## Declaration walk (appended for the dependency check only) -/

open Lean Elab Command in
def LadderReverseTrace.walk (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.type.getUsedConstants do todo := todo.push c
      if let some v := ci.value? (allowOpaque := true) then
        for c in v.getUsedConstants do todo := todo.push c
      if let .inductInfo ii := ci then
        for c in ii.ctors do todo := todo.push c
  return seen

def LadderReverseTrace.forbidden : List String :=
  ["Transcendence.Tensor", "ExtendedRiemannHypothesis.Activation",
   "ExtendedRiemannHypothesis.Price", "ExtendedRiemannHypothesis.TensorRate",
   "Reflection.Mirror", "SpectralPrice", "Recovery", "Rooted", "AxisBarrier",
   "AxisMirror", "AxisRecurring", "AxisGrowth", "GreenGridMatrix", "matrix_obstruction",
   "DerivedComparisonERH", "field_rh", "RiemannHypothesis"]

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let moduleOf (n : Name) : String :=
    match env.getModuleIdxFor? n with
    | some i => toString (env.header.moduleNames[i.toNat]!)
    | none => "(this file)"
  let mathlibLike (s : String) := s.startsWith "Mathlib" || s.startsWith "Init" ||
    s.startsWith "Lean" || s.startsWith "Std" || s.startsWith "Batteries" ||
    s.startsWith "Aesop" || s.startsWith "Qq" || s.startsWith "Plausible"
  let dedup (l : List String) : List String :=
    (l.foldl (fun (acc : List String) m => if acc.contains m then acc else m :: acc) []).mergeSort
      (fun a b => decide (a ≤ b))
  let mut report : Array String := #[]
  let mut allLines : Array String := #[]
  for root in #[``LadderReverse.noDerivedExcess_of_classBounds] do
    let all := (LadderReverseTrace.walk env #[root]).toList
    let mods := all.map moduleOf
    let pairs := all.zip mods
    let project := pairs.filter fun (_, m) => !mathlibLike m
    let strip (s : String) : String :=
      String.intercalate "ERH_NS" (s.splitOn "ExtendedRiemannHypothesis")
    let hits := (all.map toString).filter fun s =>
      LadderReverseTrace.forbidden.any fun f => ((strip s).splitOn f).length > 1
    let rh := all.contains ``RiemannHypothesis
    let projMods := dedup (project.map (·.2))
    let oaiMods := projMods.filter (·.startsWith "OAI")
    let ownMods := projMods.filter fun m => !m.startsWith "OAI"
    report := report.push s!"{root}: constants {all.length}, outside Mathlib/core {project.length}, \
      modules outside Mathlib/core {projMods.length} (OAI {oaiMods.length}, other {ownMods.length}), \
      forbidden-name hits {hits.length} {hits.take 10}"
    report := report.push s!"  Mathlib RiemannHypothesis reached: {rh}"
    report := report.push s!"  OAI modules: {oaiMods}"
    report := report.push s!"  non-OAI modules: {ownMods}"
    allLines := allLines ++ (project.map fun (n, m) => s!"{root} {m} {n}").toArray
  IO.FS.writeFile "~/ERH-Link/independent-erh-master/lean/LadderRouteB-names.txt"
    (String.intercalate "\n" allLines.toList)
  logInfo (String.intercalate "\n" report.toList)
