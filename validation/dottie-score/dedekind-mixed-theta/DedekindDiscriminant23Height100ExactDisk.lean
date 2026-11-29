import Discriminant23ClassMellinExactPanel
import Discriminant23Height100Exponentials
import Height100ExactDiskChecks

namespace FieldTarget

open Finset Complex Metric

noncomputable section

set_option exponentiation.threshold 1024

def discriminant23Height100TaylorRadius : ℝ := 63 / 256

theorem discriminant23_height100_taylor_strip {d : ℂ}
    (hd : ‖d‖ ≤ discriminant23Height100TaylorRadius) :
    0 < (discriminant23Height100Center + d).re ∧
      (discriminant23Height100Center + d).re < 1 ∧
      |(discriminant23Height100Center + d).im| ≤ 101 := by
  have hRe := abs_le.mp ((Complex.abs_re_le_norm d).trans hd)
  have hIm := (Complex.abs_im_le_norm d).trans hd
  rw [discriminant23Height100TaylorRadius] at hRe hIm
  simp only [discriminant23Height100Center, Complex.add_re, Complex.add_im]
  refine ⟨by linarith only [hRe.1], by linarith only [hRe.2], ?_⟩
  exact (abs_add_le _ _).trans (by norm_num; linarith only [hIm])

private def height100ExactTaylorModel (b : ℝ) (d : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 64, discriminant23ClassCombinationExactPanelTaylorCoeff b 200 5 64
    discriminant23Height100Center k * d ^ k

def height100Combination (base : Bool) : ℝ := if base then 2 else -1

def Height100TaylorCoefficientsEnclosed : Prop :=
  ∀ (base : Bool) (k : ℕ), k < 64 →
    ‖discriminant23ClassCombinationExactPanelTaylorCoeff (height100Combination base) 200 5 64
        discriminant23Height100Center k -
      gaussianScaled (height100TaylorNumerator base k) height100TaylorDenominator‖ ≤
      1 / 10 ^ 72

private def savedTaylorModel (base : Bool) (d : ℂ) : ℂ :=
  gaussianPolynomialEval (height100TaylorNumerators base) d / (height100TaylorDenominator : ℂ)

private theorem savedTaylorModel_eq_sum (base : Bool) (d : ℂ) :
    savedTaylorModel base d = ∑ k ∈ Finset.range 64,
      gaussianScaled (height100TaylorNumerator base k) height100TaylorDenominator * d ^ k := by
  rw [savedTaylorModel, height100TaylorNumerators, gaussianPolynomialEval_ofFn]
  have hFinite :
      (∑ k : Fin 64, (height100TaylorNumerator base k.val : ℂ) * d ^ k.val) =
        ∑ k ∈ Finset.range 64, (height100TaylorNumerator base k : ℂ) * d ^ k :=
    Fin.sum_univ_eq_sum_range (fun k ↦ (height100TaylorNumerator base k : ℂ) * d ^ k) 64
  rw [hFinite, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  unfold gaussianScaled
  ring

private theorem savedTaylorModel_error (hCoeff : Height100TaylorCoefficientsEnclosed)
    (base : Bool) {d : ℂ} (hd : ‖d‖ ≤ 3 / 8)
    (hlo : 0 ≤ (discriminant23Height100Center + d).re)
    (hhi : (discriminant23Height100Center + d).re ≤ 1)
    (hT : |(discriminant23Height100Center + d).im| ≤ 101) :
    ‖discriminant23ClassCombinationReading (height100Combination base)
        (discriminant23Height100Center + d) - savedTaylorModel base d‖ ≤ 1 / (2 * 10 ^ 69) := by
  have hHalf : ‖d‖ ≤ 1 / 2 := hd.trans (by norm_num)
  have hB : |height100Combination base| ≤ 2 := by cases base <;> norm_num [height100Combination]
  have hModel := discriminant23_classCombination_exact_panel_taylor_error_scaled_moment
    (T := 101) (P := 64) (by norm_num) (by norm_num) hB
    (by norm_num [discriminant23Height100Center]) (by norm_num [discriminant23Height100Center])
    hlo hhi hT hd (by norm_num)
  have hAnalytic : ‖discriminant23ClassCombinationReading (height100Combination base)
      (discriminant23Height100Center + d) - height100ExactTaylorModel (height100Combination base) d‖ ≤
      49 / 10 ^ 71 := hModel.trans (by norm_num [Nat.factorial])
  have hPows : (∑ k ∈ Finset.range 64, (1 / 2 : ℝ) ^ k) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    norm_num
  have hRounded : ‖height100ExactTaylorModel (height100Combination base) d -
        savedTaylorModel base d‖ ≤ 2 / 10 ^ 72 := by
    rw [height100ExactTaylorModel, savedTaylorModel_eq_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun k ↦ (1 / 10 ^ 72 : ℝ) * (1 / 2 : ℝ) ^ k) ?_).trans ?_)
    · intro k hk
      rw [← sub_mul, norm_mul, norm_pow]
      exact mul_le_mul (hCoeff base k (Finset.mem_range.mp hk))
        (pow_le_pow_left₀ (norm_nonneg _) hHalf _) (pow_nonneg (norm_nonneg _) _) (by positivity)
    · rw [← Finset.mul_sum, div_eq_mul_inv (2 : ℝ)]
      exact (mul_le_mul_of_nonneg_left hPows (by positivity)).trans_eq (by ring)
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hAnalytic hRounded)).trans (by norm_num)

private theorem poleNumerator_eval (d : ℂ) :
    gaussianPolynomialEval height100PoleNumerator d =
      16 * ((discriminant23Height100Center + d) * (1 - (discriminant23Height100Center + d))) := by
  let c := discriminant23Height100Center
  have ha : ((⟨160003, -800⟩ : GaussianInt) : ℂ) = 16 * (c * (1 - c)) := by
    apply Complex.ext <;>
      norm_num [c, discriminant23Height100Center, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im]
  have hb : ((⟨-8, -3200⟩ : GaussianInt) : ℂ) = 16 * (1 - 2 * c) := by
    apply Complex.ext <;>
      norm_num [c, discriminant23Height100Center, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im]
  have hc : ((⟨-16, 0⟩ : GaussianInt) : ℂ) = -16 := by
    apply Complex.ext <;> norm_num
  change _ = 16 * ((c + d) * (1 - (c + d)))
  simp only [height100PoleNumerator, gaussianPolynomialEval, mul_zero, add_zero, ha, hb, hc]
  ring

private theorem baseModelNumerator_eval (d : ℂ) :
    gaussianPolynomialEval height100BaseModelNumerator d / ((16 * height100TaylorDenominator : ℕ) : ℂ) =
      ((discriminant23Height100Center + d) * (1 - (discriminant23Height100Center + d))) *
        savedTaylorModel true d - 3 / 2 := by
  have hPositive : 0 < height100TaylorDenominator := by
    unfold height100TaylorDenominator
    positivity
  have hD : (height100TaylorDenominator : ℂ) ≠ 0 := by exact_mod_cast hPositive.ne'
  have hConst : ((⟨-24 * (height100TaylorDenominator : ℤ), 0⟩ : GaussianInt) : ℂ) =
      -24 * (height100TaylorDenominator : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [height100BaseModelNumerator, gaussianPolynomialEval_add, gaussianPolynomialEval_mul, poleNumerator_eval]
  simp only [gaussianPolynomialEval, mul_zero, add_zero, hConst, savedTaylorModel, Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp
  ring

private theorem norm_pole_factor_le {w : ℂ} (hlo : 0 < w.re) (hhi : w.re < 1)
    (ht : |w.im| ≤ 101) : ‖w * (1 - w)‖ ≤ 10404 := by
  have hw : ‖w‖ ≤ 102 := (Complex.norm_le_abs_re_add_abs_im w).trans (by
    rw [abs_of_nonneg hlo.le]
    linarith only [hhi, ht])
  have hw' : ‖1 - w‖ ≤ 102 := (Complex.norm_le_abs_re_add_abs_im (1 - w)).trans (by
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub, abs_neg]
    rw [abs_of_nonneg (by linarith only [hhi] : 0 ≤ 1 - w.re)]
    linarith only [hlo, ht])
  rw [norm_mul]
  exact (mul_le_mul hw hw' (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem height100_factor_readings_ne_zero (hCoeff : Height100TaylorCoefficientsEnclosed)
    {d : ℂ} (hd : ‖d‖ ≤ 3 / 8)
    (hlo : 0 < (discriminant23Height100Center + d).re)
    (hhi : (discriminant23Height100Center + d).re < 1) :
    let w := discriminant23Height100Center + d
    (w * (1 - w) * discriminant23ClassCombinationReading 2 w - 3 / 2) ≠ 0 ∧
      discriminant23ClassCombinationReading (-1) w ≠ 0 := by
  let w := discriminant23Height100Center + d
  have hT : |w.im| ≤ 101 := by
    have hIm := (Complex.abs_im_le_norm d).trans hd
    simp only [w, discriminant23Height100Center, Complex.add_im]
    exact (abs_add_le _ _).trans (by norm_num; linarith only [hIm])
  have hRadius : ‖d‖ ≤ (((3 / 8 : ℚ)) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hd
  have hD : 0 < height100TaylorDenominator := by unfold height100TaylorDenominator; positivity
  have hD' : 0 < 16 * height100TaylorDenominator := by positivity
  have hA : ‖discriminant23ClassCombinationReading 2 w - savedTaylorModel true d‖ ≤ 1 / (2 * 10 ^ 69) :=
    savedTaylorModel_error hCoeff true hd hlo.le hhi.le hT
  have hB : ‖discriminant23ClassCombinationReading (-1) w - savedTaylorModel false d‖ ≤ 1 / (2 * 10 ^ 69) :=
    savedTaylorModel_error hCoeff false hd hlo.le hhi.le hT
  have hWa : ‖gaussianPolynomialEval height100BaseWeight d‖ ≤ 5 * 10 ^ 63 :=
    (norm_gaussianPolynomialEval_le_l1 _ hRadius).trans (by exact_mod_cast height100_base_weight_bound_wide)
  have hWb : ‖gaussianPolynomialEval height100CharacterWeight d‖ ≤ 115 * 10 ^ 67 :=
    (norm_gaussianPolynomialEval_le_l1 _ hRadius).trans (by exact_mod_cast height100_character_weight_bound_wide)
  have hRa := norm_gaussianPolynomial_weighted_residual_le _ _ hD' hRadius
    height100_base_residual_bound_wide
  have hRb := norm_gaussianPolynomial_weighted_residual_le _ _ hD hRadius
    height100_character_residual_bound_wide
  have hRa' : ‖gaussianPolynomialEval height100BaseWeight d *
      (w * (1 - w) * savedTaylorModel true d - 3 / 2) + I‖ ≤ 1 / 10 ^ 7 := by
    rw [baseModelNumerator_eval] at hRa
    norm_num at hRa ⊢
    exact hRa
  have hRb' : ‖gaussianPolynomialEval height100CharacterWeight d *
      savedTaylorModel false d + I‖ ≤ 2 / 5 := by
    unfold savedTaylorModel
    norm_num at hRb ⊢
    exact hRb
  have hClear : ‖(w * (1 - w) * discriminant23ClassCombinationReading 2 w - 3 / 2) -
      (w * (1 - w) * savedTaylorModel true d - 3 / 2)‖ ≤ 10404 * (1 / (2 * 10 ^ 69)) := by
    rw [show (w * (1 - w) * discriminant23ClassCombinationReading 2 w - 3 / 2) -
        (w * (1 - w) * savedTaylorModel true d - 3 / 2) =
      w * (1 - w) * (discriminant23ClassCombinationReading 2 w - savedTaylorModel true d) by ring,
      norm_mul]
    exact mul_le_mul (norm_pole_factor_le hlo hhi hT) hA (norm_nonneg _) (by norm_num)
  exact ⟨ne_zero_of_weighted_reading_budget hWa hRa' hClear (by norm_num),
    ne_zero_of_weighted_reading_budget hWb hRb' hB (by norm_num)⟩

/-- On the part of the radius-3/8 disk inside the strip, the original two
Taylor tables suffice for the same nonvanishing conclusion. -/
theorem discriminant23_height100_ne_zero_of_exact_coefficients_within_strip
    (hCoeff : Height100TaylorCoefficientsEnclosed) {w : ℂ}
    (hlo : 0 < w.re) (hhi : w.re < 1) (hd : ‖w - discriminant23Height100Center‖ ≤ 3 / 8) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 ∧
      mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0 ∧
      discriminant23CharacterFold w ≠ 0 := by
  let d := w - discriminant23Height100Center
  have heq : discriminant23Height100Center + d = w := by dsimp only [d]; ring
  have hFactors := height100_factor_readings_ne_zero hCoeff hd
    (by rw [heq]; exact hlo) (by rw [heq]; exact hhi)
  dsimp only at hFactors
  rw [heq] at hFactors
  obtain ⟨hBase, hCharacter⟩ := hFactors
  have h₀ : w ≠ 0 := by rintro rfl; norm_num at hlo
  have h₁ : w ≠ 1 := by rintro rfl; norm_num at hhi
  have hP : w * (1 - w) ≠ 0 := mul_ne_zero h₀ (sub_ne_zero.mpr h₁.symm)
  have hProduct : discriminant23CompletedClassProduct w ≠ 0 := by
    unfold discriminant23CompletedClassProduct
    rw [← discriminant23_classCombinationReading_two, ← discriminant23_classCombinationReading_neg_one]
    apply mul_ne_zero _ (pow_ne_zero _ hCharacter)
    intro h
    apply hBase
    have hId : w * (1 - w) * (discriminant23ClassCombinationReading 2 w - (3 / 2) / (w * (1 - w))) =
        w * (1 - w) * discriminant23ClassCombinationReading 2 w - 3 / 2 := by field_simp
    rw [← hId, h, mul_zero]
  have hL : mixedThetaContinuation Discriminant23GaloisField w ≠ 0 := by
    intro h
    have hReading := (mixedThetaCompletedReading_zero_iff Discriminant23GaloisField w hlo hhi).mpr h
    rw [discriminant23_completedReading_eq_classProduct w hlo hhi] at hReading
    exact (mul_ne_zero (by norm_num) hProduct) hReading
  have hLift := (discriminant23_dedekind_zero_iff_base_or_character w hlo hhi).mpr
  exact ⟨hL, fun h ↦ hL (hLift (.inl h)), fun h ↦ hL (hLift (.inr h))⟩

/-- The original closed disk lies entirely inside the strip. -/
theorem discriminant23_height100_ne_zero_of_exact_coefficients
    (hCoeff : Height100TaylorCoefficientsEnclosed) {w : ℂ}
    (hw : w ∈ closedBall discriminant23Height100Center discriminant23Height100TaylorRadius) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 ∧
      mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0 ∧
      discriminant23CharacterFold w ≠ 0 := by
  have hd : ‖w - discriminant23Height100Center‖ ≤ discriminant23Height100TaylorRadius := by
    simpa only [mem_closedBall, dist_eq_norm] using hw
  obtain ⟨hlo, hhi, _⟩ := discriminant23_height100_taylor_strip hd
  rw [show discriminant23Height100Center + (w - discriminant23Height100Center) = w by ring] at hlo hhi
  exact discriminant23_height100_ne_zero_of_exact_coefficients_within_strip hCoeff hlo hhi
    (hd.trans (by norm_num [discriminant23Height100TaylorRadius]))

#check @discriminant23_height100_ne_zero_of_exact_coefficients
#print Height100TaylorCoefficientsEnclosed
#print axioms discriminant23_height100_ne_zero_of_exact_coefficients
#print axioms discriminant23_height100_ne_zero_of_exact_coefficients_within_strip

end
end FieldTarget
