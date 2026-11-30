import TwoCutoffMellin
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Fourier inversion recovers the two-cutoff window from its analytic
reading on any vertical line in the domain of absolute convergence. -/

namespace RampPrimeWindow

open Complex Filter MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt FourierTransform RealInnerProductSpace Topology

noncomputable section

/-- The vertical line using the frequency convention of the Fourier transform. -/
def twoCutoffLine (c t : ℝ) : ℂ := c + (↑(2 * Real.pi * t) : ℂ) * I

@[simp] theorem twoCutoffLine_re (c t : ℝ) : (twoCutoffLine c t).re = c := by
  simp [twoCutoffLine, mul_re]

@[simp] theorem twoCutoffLine_im (c t : ℝ) : (twoCutoffLine c t).im = 2 * Real.pi * t := by
  simp [twoCutoffLine, mul_im]

/-- The window's transform on the initial line of integration. -/
def twoCutoffContour (F : ℂ → ℂ) (c t : ℝ) : ℂ :=
  let s := twoCutoffLine c t
  twoCutoffMultiplier s * (F s / (s * (s - 1)))

private def dampedWindow (f : ℕ → ℝ) (c u : ℝ) : ℂ :=
  (logTwoCutoffRamp f u : ℂ) * exp (-((c - 1 / 2 : ℝ) : ℂ) * (u : ℂ))

private theorem logTwoCutoffRamp_of_nonpos (f : ℕ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    logTwoCutoffRamp f u = 0 := by
  have hx : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
  rw [logTwoCutoffRamp_eq, twoCutoffRamp,
    centeredRamp_vanish_before_two _ (by linarith : 2 * Real.exp u ≤ 2),
    centeredRamp_vanish_before_two _ (by linarith : Real.exp u ≤ 2)]
  simp

private theorem continuousAt_twoCutoffRamp (f : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (twoCutoffRamp f) x := by
  let N := ⌊2 * (x + 1)⌋₊ + 1
  let g (y : ℝ) := ∑ n ∈ Finset.range N, Λ n * f n * twoCutoffWeight (y / n)
  have hG : Continuous g := by
    unfold g twoCutoffWeight
    exact continuous_finsetSum _ fun n _ ↦
      continuous_const.mul (continuous_const.min (((continuous_id.div_const _).sub
        continuous_const).max continuous_const))
  apply hG.continuousAt.congr
  filter_upwards [Ioo_mem_nhds hx (lt_add_one x)] with y hy
  rw [twoCutoffRamp_eq_sum f hy.1.le]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
    (Nat.floor_mono (by linarith only [hy.2]))))
  intro n _ hn
  have hfloor : ⌊2 * y⌋₊ < n := by simpa using hn
  have hny := (Nat.floor_lt (show 0 ≤ 2 * y by linarith only [hy.1])).mp hfloor
  have hnpos : 0 < (n : ℝ) := by linarith only [hy.1, hny]
  have hHalf : y / n ≤ 1 / 2 := (div_le_iff₀ hnpos).mpr (by linarith)
  rw [twoCutoffWeight_of_le_half hHalf, mul_zero]

private theorem dampedWindow_continuous (f : ℕ → ℝ) (c : ℝ) :
    Continuous (dampedWindow f c) := by
  have h : Continuous (logTwoCutoffRamp f) := by
    rw [continuous_iff_continuousAt]
    intro u
    rw [show logTwoCutoffRamp f = fun v ↦
      twoCutoffRamp (fun n ↦ -f n) (Real.exp v) * Real.exp (-(1 / 2 : ℝ) * v)
      from funext (logTwoCutoffRamp_eq f)]
    exact ((continuousAt_twoCutoffRamp _ (Real.exp_pos u)).comp
      Real.continuous_exp.continuousAt).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
  exact (continuous_ofReal.comp h).mul
    (continuous_exp.comp (continuous_const.mul continuous_ofReal))

private theorem dampedWindow_integrable {f : ℕ → ℝ} {F : ℂ → ℂ} {c : ℝ}
    (hc : 1 < c) (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (coefficients f) s (F s)) :
    Integrable (dampedWindow f c) := by
  let ℓ := Real.log 2
  let z : ℂ := (c - 1 / 2 : ℝ)
  let G (u : ℝ) : ℂ := (logCenteredRamp f 0 u : ℂ) * exp (-z * u)
  have hh : z + ((1 / 2 : ℝ) : ℂ) = (c : ℂ) := by
    simp [z, sub_add_cancel]
  have hG : IntegrableOn G (Ioi 0) :=
    logUncenteredRamp_laplace_integrable_of_hasSum (z := z)
      (by rw [hh, ofReal_re]; exact hc)
      (by rw [hh]; exact hF (c : ℂ) (by simpa using hc))
  have hTranslate : MeasurePreserving (fun u : ℝ ↦ u + ℓ) volume volume :=
    measurePreserving_add_right volume ℓ
  have hEmbed : MeasurableEmbedding (fun u : ℝ ↦ u + ℓ) :=
    (Homeomorph.addRight ℓ).measurableEmbedding
  have hPreimage : (fun u : ℝ ↦ u + ℓ) ⁻¹' Ioi ℓ = Ioi 0 := by
    ext u
    simp
  have hShift : IntegrableOn (fun u : ℝ ↦ G (u + ℓ)) (Ioi 0) := by
    rw [← hPreimage]
    exact (hTranslate.integrableOn_comp_preimage hEmbed).2
      (hG.mono_set fun _ hu ↦ (Real.log_nonneg (by norm_num)).trans_lt hu)
  let k : ℂ := (Real.exp (-(1 / 2 : ℝ) * ℓ) : ℝ) * exp (z * (ℓ : ℂ))
  have hPoint (u : ℝ) : dampedWindow f c u = G u - k * G (u + ℓ) := by
    have he : exp (z * (ℓ : ℂ)) * exp (-z * ((u + ℓ : ℝ) : ℂ)) = exp (-z * u) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    have hProduct : k * G (u + ℓ) =
        (↑(Real.exp (-(1 / 2 : ℝ) * ℓ)) : ℂ) *
          (logCenteredRamp f 0 (u + ℓ) : ℂ) * exp (-z * u) := by
      calc
        _ = (↑(Real.exp (-(1 / 2 : ℝ) * ℓ)) : ℂ) *
            (logCenteredRamp f 0 (u + ℓ) : ℂ) *
            (exp (z * (ℓ : ℂ)) * exp (-z * ((u + ℓ : ℝ) : ℂ))) := by
          dsimp only [k, G]
          ring
        _ = _ := by rw [he]
    rw [hProduct]
    change ((logTwoCutoffRamp f u : ℂ) * exp (-z * u)) = _
    simp only [logTwoCutoffRamp, ofReal_sub, ofReal_mul, sub_mul, G, ℓ]
  rw [funext hPoint]
  apply (hG.sub (hShift.const_mul k)).integrable_of_forall_notMem_eq_zero
  intro u hu
  change G u - k * G (u + ℓ) = 0
  rw [← hPoint, dampedWindow, logTwoCutoffRamp_of_nonpos f (le_of_not_gt hu), ofReal_zero, zero_mul]

private theorem fourier_dampedWindow {f : ℕ → ℝ} {F : ℂ → ℂ} {c : ℝ}
    (hc : 1 < c) (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (coefficients f) s (F s)) :
    𝓕 (dampedWindow f c) = twoCutoffContour F c := by
  funext t
  let z := twoCutoffLine c t - ((1 / 2 : ℝ) : ℂ)
  have hRe : 1 < (z + ((1 / 2 : ℝ) : ℂ)).re := by simpa [z] using hc
  have hZ : z + ((1 / 2 : ℝ) : ℂ) = twoCutoffLine c t := sub_add_cancel _ _
  have hPoint (u : ℝ) :
      exp ((↑(-2 * Real.pi * ⟪u, t⟫) : ℂ) * I) • dampedWindow f c u =
        (logTwoCutoffRamp f u : ℂ) * exp (-z * u) := by
    rw [smul_eq_mul, dampedWindow, mul_left_comm, ← exp_add]
    congr 2
    simp only [z, twoCutoffLine, Real.inner_apply]
    push_cast
    ring
  rw [Real.fourier_eq']
  simp_rw [hPoint]
  have hZero (u : ℝ) (hu : u ∉ Ioi (0 : ℝ)) :
      (logTwoCutoffRamp f u : ℂ) * exp (-z * u) = 0 := by
    rw [logTwoCutoffRamp_of_nonpos f (le_of_not_gt hu), ofReal_zero, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
  simpa only [hZ, twoCutoffContour] using
    (logTwoCutoffRamp_laplace_of_hasSum hRe (hF _ hRe))

private theorem contour_integrable {f : ℕ → ℝ} {F : ℂ → ℂ} {c : ℝ}
    (hc : 1 < c) (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (coefficients f) s (F s)) :
    Integrable (twoCutoffContour F c) := by
  let A := ∑' n, ‖LSeries.term (coefficients f) (c : ℂ) n‖
  have hA : 0 ≤ A := tsum_nonneg (fun _ ↦ norm_nonneg _)
  have hC := (hF (c : ℂ) (by simpa using hc)).summable.norm
  let B := 1 + Real.exp ((c - 1) * Real.log 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let d : ℝ := min 1 ((c - 1) ^ 2)
  have hd : 0 < d := lt_min one_pos (sq_pos_of_pos (sub_pos.mpr hc))
  have hH : Integrable (fun t : ℝ ↦ (B * A / d) * (1 + t ^ 2)⁻¹) := by
    have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) (r := 2)
      (by simp)
    convert h.const_mul (B * A / d) using 1
    funext t
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, Real.norm_eq_abs, sq_abs]
  have hCont : Continuous (𝓕 (dampedWindow f c)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (dampedWindow_integrable hc hF)
  rw [fourier_dampedWindow hc hF] at hCont
  apply hH.mono' hCont.aestronglyMeasurable
  filter_upwards with t
  let s := twoCutoffLine c t
  have hs : 1 < s.re := by simpa [s] using hc
  have hTerm : (fun n ↦ ‖LSeries.term (coefficients f) s n‖) =
      (fun n ↦ ‖LSeries.term (coefficients f) (c : ℂ) n‖) := by
    funext n
    simp only [LSeries.norm_term_eq, s, twoCutoffLine_re, ofReal_re]
  have hFBound : ‖F s‖ ≤ A := by
    rw [← (hF s hs).tsum_eq]
    have hNorm := norm_tsum_le_tsum_norm (hTerm.symm ▸ hC)
    rwa [hTerm] at hNorm
  have hMBound : ‖twoCutoffMultiplier s‖ ≤ B := by
    unfold twoCutoffMultiplier
    refine (norm_sub_le _ _).trans_eq ?_
    simp only [B, norm_one, norm_exp, mul_re, sub_re, one_re, ofReal_re, ofReal_im,
      s, twoCutoffLine_re, mul_zero, sub_zero]
  have hsNorm : ‖s‖ ^ 2 = c ^ 2 + (2 * Real.pi * t) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, twoCutoffLine_re, twoCutoffLine_im]
    ring
  have hs1Norm : ‖s - 1‖ ^ 2 = (c - 1) ^ 2 + (2 * Real.pi * t) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero,
      twoCutoffLine_re, twoCutoffLine_im]
    ring
  have hComp : ‖s - 1‖ ≤ ‖s‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hs1Norm, hsNorm]
    nlinarith
  have hPi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hProduct : d * (1 + t ^ 2) ≤ ‖s‖ * ‖s - 1‖ := by
    calc
      _ ≤ (c - 1) ^ 2 + (2 * Real.pi * t) ^ 2 := by
        have h₁ : d ≤ (c - 1) ^ 2 := min_le_right _ _
        have h₂ : d * t ^ 2 ≤ (2 * Real.pi * t) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            ((min_le_left _ _).trans (by nlinarith only [hPi, sq_nonneg (2 * Real.pi - 1)]))
            (sq_nonneg t)
        linarith only [h₁, h₂]
      _ = ‖s - 1‖ ^ 2 := hs1Norm.symm
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hComp (norm_nonneg _)
  have hPos : 0 < d * (1 + t ^ 2) := mul_pos hd (by positivity)
  change ‖twoCutoffMultiplier s * (F s / (s * (s - 1)))‖ ≤ _
  rw [norm_mul, norm_div, norm_mul]
  calc
    _ ≤ B * (A / (‖s‖ * ‖s - 1‖)) :=
      mul_le_mul hMBound (div_le_div_of_nonneg_right hFBound (by positivity))
        (by positivity) hB
    _ ≤ B * (A / (d * (1 + t ^ 2))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hA hPos hProduct) hB
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The real two-cutoff sum at every positive cutoff is recovered from the
analytic reading. The sign in the denominator matches the signed sum. -/
theorem twoCutoffRamp_eq_contour {f : ℕ → ℝ} {F : ℂ → ℂ} {c : ℝ}
    (hc : 1 < c) (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (coefficients f) s (F s))
    (u : ℝ) :
    (twoCutoffRamp (fun n ↦ -f n) (Real.exp u) : ℂ) =
      exp ((c : ℂ) * (u : ℂ)) *
        ∫ t : ℝ, exp ((↑(2 * Real.pi * t * u) : ℂ) * I) * twoCutoffContour F c t := by
  have hInv := (dampedWindow_integrable hc hF).fourierInv_fourier_eq
    ((fourier_dampedWindow hc hF).symm ▸ contour_integrable hc hF)
    ((dampedWindow_continuous f c).continuousAt (x := u))
  rw [fourier_dampedWindow hc hF, Real.fourierInv_eq'] at hInv
  simp only [Real.inner_apply, smul_eq_mul, ← mul_assoc] at hInv
  rw [hInv, dampedWindow, logTwoCutoffRamp_eq, ofReal_mul, ofReal_exp]
  let r : ℂ := twoCutoffRamp (fun n ↦ -f n) (Real.exp u)
  let p : ℂ := (c : ℂ) * (u : ℂ)
  let d : ℂ := (-(1 / 2 : ℝ) * u : ℝ)
  let v : ℂ := -((c - 1 / 2 : ℝ) : ℂ) * (u : ℂ)
  change r = exp p * ((r * exp d) * exp v)
  have h : p + d + v = 0 := by
    dsimp only [p, d, v]
    push_cast
    ring
  calc
    _ = r * exp (p + d + v) := by rw [h, exp_zero, mul_one]
    _ = _ := by rw [exp_add, exp_add]; ring

#print axioms twoCutoffRamp_eq_contour

end
end RampPrimeWindow
