import Discriminant23ClassMellinRefinedTaylor
import Height58RefinedDiskChecks

namespace FieldTarget

open Finset Complex Metric

noncomputable section

set_option exponentiation.threshold 1024

def height58RefinedCombination (base : Bool) : ℝ := if base then 2 else -1

def Height58RefinedCoefficientsEnclosed : Prop :=
  ∀ (base : Bool) (k : ℕ), k < 48 →
    ‖discriminant23ClassCombinationRefinedTaylorCoeff (height58RefinedCombination base) 128 5 128
        discriminant23Height58TaylorCenter k -
      gaussianScaled (height58RefinedTaylorNumerator base k) height58RefinedTaylorDenominator‖ ≤
      1 / 10 ^ 50

private def savedTaylorModel (base : Bool) (d : ℂ) : ℂ :=
  gaussianPolynomialEval (height58RefinedTaylorNumerators base) d / (height58RefinedTaylorDenominator : ℂ)

private theorem savedTaylorModel_eq_sum (base : Bool) (d : ℂ) :
    savedTaylorModel base d = ∑ k ∈ Finset.range 48,
      gaussianScaled (height58RefinedTaylorNumerator base k) height58RefinedTaylorDenominator * d ^ k := by
  rw [savedTaylorModel, height58RefinedTaylorNumerators, gaussianPolynomialEval_ofFn]
  have hFinite :
      (∑ k : Fin 48, (height58RefinedTaylorNumerator base k.val : ℂ) * d ^ k.val) =
        ∑ k ∈ Finset.range 48, (height58RefinedTaylorNumerator base k : ℂ) * d ^ k :=
    Fin.sum_univ_eq_sum_range (fun k ↦ (height58RefinedTaylorNumerator base k : ℂ) * d ^ k) 48
  rw [hFinite, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  unfold gaussianScaled
  ring

private theorem savedTaylorModel_error (hCoeff : Height58RefinedCoefficientsEnclosed)
    (base : Bool) {d : ℂ} (hd : ‖d‖ ≤ discriminant23Height58TaylorRadius) :
    ‖discriminant23ClassCombinationReading (height58RefinedCombination base)
        (discriminant23Height58TaylorCenter + d) - savedTaylorModel base d‖ ≤ 2 / 10 ^ 48 := by
  have hUnit : ‖d‖ ≤ 1 := hd.trans (by norm_num [discriminant23Height58TaylorRadius])
  have hB : |height58RefinedCombination base| ≤ 2 := by cases base <;> norm_num [height58RefinedCombination]
  have hModel := discriminant23_classCombination_taylor_error_height58 hB hd
  have hRounded : ‖discriminant23Height58TaylorModel (height58RefinedCombination base) d -
        savedTaylorModel base d‖ ≤ 48 / 10 ^ 50 := by
    rw [discriminant23Height58TaylorModel, savedTaylorModel_eq_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ (1 / 10 ^ 50 : ℝ)) ?_).trans_eq ?_)
    · intro k hk
      rw [← sub_mul, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hUnit)).trans (hCoeff base k (Finset.mem_range.mp hk))
    · simp [div_eq_mul_inv]
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hModel hRounded)).trans (by norm_num)

private theorem poleNumerator_eval (d : ℂ) :
    gaussianPolynomialEval height58PoleNumerator d =
      16 * ((discriminant23Height58TaylorCenter + d) * (1 - (discriminant23Height58TaylorCenter + d))) := by
  let c := discriminant23Height58TaylorCenter
  have ha : ((⟨53827, -464⟩ : GaussianInt) : ℂ) = 16 * (c * (1 - c)) := by
    apply Complex.ext <;>
      norm_num [c, discriminant23Height58TaylorCenter, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im]
  have hb : ((⟨-8, -1856⟩ : GaussianInt) : ℂ) = 16 * (1 - 2 * c) := by
    apply Complex.ext <;>
      norm_num [c, discriminant23Height58TaylorCenter, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im]
  have hc : ((⟨-16, 0⟩ : GaussianInt) : ℂ) = -16 := by
    apply Complex.ext <;> norm_num
  change _ = 16 * ((c + d) * (1 - (c + d)))
  simp only [height58PoleNumerator, gaussianPolynomialEval, mul_zero, add_zero, ha, hb, hc]
  ring

private theorem baseModelNumerator_eval (d : ℂ) :
    gaussianPolynomialEval height58BaseModelNumerator d / ((16 * height58RefinedTaylorDenominator : ℕ) : ℂ) =
      ((discriminant23Height58TaylorCenter + d) * (1 - (discriminant23Height58TaylorCenter + d))) *
        savedTaylorModel true d - 3 / 2 := by
  have hPositive : 0 < height58RefinedTaylorDenominator := by
    unfold height58RefinedTaylorDenominator
    positivity
  have hD : (height58RefinedTaylorDenominator : ℂ) ≠ 0 := by exact_mod_cast hPositive.ne'
  have hConst : ((⟨-24 * (height58RefinedTaylorDenominator : ℤ), 0⟩ : GaussianInt) : ℂ) =
      -24 * (height58RefinedTaylorDenominator : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [height58BaseModelNumerator, gaussianPolynomialEval_add, gaussianPolynomialEval_mul, poleNumerator_eval]
  simp only [gaussianPolynomialEval, mul_zero, add_zero, hConst, savedTaylorModel, Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp
  ring

private theorem norm_pole_factor_le {w : ℂ} (hlo : 0 < w.re) (hhi : w.re < 1)
    (ht : |w.im| ≤ 59) : ‖w * (1 - w)‖ ≤ 3600 := by
  have hw : ‖w‖ ≤ 60 := (Complex.norm_le_abs_re_add_abs_im w).trans (by
    rw [abs_of_nonneg hlo.le]
    linarith only [hhi, ht])
  have hw' : ‖1 - w‖ ≤ 60 := (Complex.norm_le_abs_re_add_abs_im (1 - w)).trans (by
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub, abs_neg]
    rw [abs_of_nonneg (by linarith only [hhi] : 0 ≤ 1 - w.re)]
    linarith only [hlo, ht])
  rw [norm_mul]
  exact (mul_le_mul hw hw' (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem height58_factor_readings_ne_zero (hCoeff : Height58RefinedCoefficientsEnclosed)
    {d : ℂ} (hd : ‖d‖ ≤ discriminant23Height58TaylorRadius) :
    let w := discriminant23Height58TaylorCenter + d
    (w * (1 - w) * discriminant23ClassCombinationReading 2 w - 3 / 2) ≠ 0 ∧
      discriminant23ClassCombinationReading (-1) w ≠ 0 := by
  let w := discriminant23Height58TaylorCenter + d
  obtain ⟨hlo, hhi, hT⟩ := discriminant23_height58_taylor_strip hd
  have hRadius : ‖d‖ ≤ (((63 / 256 : ℚ)) : ℝ) := by
    simpa only [discriminant23Height58TaylorRadius, Rat.cast_div, Rat.cast_ofNat] using hd
  have hD : 0 < height58RefinedTaylorDenominator := by unfold height58RefinedTaylorDenominator; positivity
  have hD' : 0 < 16 * height58RefinedTaylorDenominator := by positivity
  have hA : ‖discriminant23ClassCombinationReading 2 w - savedTaylorModel true d‖ ≤ 2 / 10 ^ 48 :=
    savedTaylorModel_error hCoeff true hd
  have hB : ‖discriminant23ClassCombinationReading (-1) w - savedTaylorModel false d‖ ≤ 2 / 10 ^ 48 :=
    savedTaylorModel_error hCoeff false hd
  have hWa : ‖gaussianPolynomialEval height58BaseWeight d‖ ≤ 3 * 10 ^ 36 :=
    (norm_gaussianPolynomialEval_le_l1 _ hRadius).trans (by exact_mod_cast height58_base_weight_bound)
  have hWb : ‖gaussianPolynomialEval height58CharacterWeight d‖ ≤ 3 * 10 ^ 39 :=
    (norm_gaussianPolynomialEval_le_l1 _ hRadius).trans (by exact_mod_cast height58_character_weight_bound)
  have hRa := norm_gaussianPolynomial_weighted_residual_le _ _ hD' hRadius height58_base_residual_bound
  have hRb := norm_gaussianPolynomial_weighted_residual_le _ _ hD hRadius height58_character_residual_bound
  have hRa' : ‖gaussianPolynomialEval height58BaseWeight d *
      (w * (1 - w) * savedTaylorModel true d - 3 / 2) + I‖ ≤ 1 / 20000 := by
    rw [baseModelNumerator_eval] at hRa
    simpa only [w, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hRa
  have hRb' : ‖gaussianPolynomialEval height58CharacterWeight d *
      savedTaylorModel false d + I‖ ≤ 1 / 20000 := by
    simpa only [savedTaylorModel, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hRb
  have hClear : ‖(w * (1 - w) * discriminant23ClassCombinationReading 2 w - 3 / 2) -
      (w * (1 - w) * savedTaylorModel true d - 3 / 2)‖ ≤ 3600 * (2 / 10 ^ 48) := by
    rw [show (w * (1 - w) * discriminant23ClassCombinationReading 2 w - 3 / 2) -
        (w * (1 - w) * savedTaylorModel true d - 3 / 2) =
      w * (1 - w) * (discriminant23ClassCombinationReading 2 w - savedTaylorModel true d) by ring,
      norm_mul]
    exact mul_le_mul (norm_pole_factor_le hlo hhi hT) hA (norm_nonneg _) (by norm_num)
  exact ⟨ne_zero_of_weighted_reading_budget hWa hRa' hClear (by norm_num),
    ne_zero_of_weighted_reading_budget hWb hRb' hB (by norm_num)⟩

/-- The disk exclusion uses only the 96 enclosures of the two exact Taylor tables.
The weights and both polynomial residuals are checked using integer data. -/
theorem discriminant23_height58_ne_zero_of_refined_coefficients
    (hCoeff : Height58RefinedCoefficientsEnclosed) {w : ℂ}
    (hw : w ∈ closedBall discriminant23Height58TaylorCenter discriminant23Height58TaylorRadius) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 ∧
      mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0 ∧
      discriminant23CharacterFold w ≠ 0 := by
  let d := w - discriminant23Height58TaylorCenter
  have hd : ‖d‖ ≤ discriminant23Height58TaylorRadius := by
    simpa only [d, mem_closedBall, dist_eq_norm] using hw
  have heq : discriminant23Height58TaylorCenter + d = w := by dsimp only [d]; ring
  obtain ⟨hlo, hhi, _⟩ := discriminant23_height58_taylor_strip hd
  rw [heq] at hlo hhi
  have hFactors := height58_factor_readings_ne_zero hCoeff hd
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

#check @discriminant23_height58_ne_zero_of_refined_coefficients
#print Height58RefinedCoefficientsEnclosed
#print axioms discriminant23_height58_ne_zero_of_refined_coefficients

end
end FieldTarget
