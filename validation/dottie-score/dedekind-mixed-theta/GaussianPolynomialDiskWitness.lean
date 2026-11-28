import DottieGaussianPolynomial
import GaussianRationalPolynomial

namespace FieldTarget

open Complex

noncomputable section

def gaussianPolynomialL1Bound : List GaussianInt → ℚ → ℚ
  | [], _ => 0
  | a :: tail, r => (gaussianL1 a : ℚ) + r * gaussianPolynomialL1Bound tail r

theorem norm_gaussianPolynomialEval_le_l1 (coefficients : List GaussianInt) {z : ℂ} {r : ℚ}
    (hz : ‖z‖ ≤ (r : ℝ)) :
    ‖gaussianPolynomialEval coefficients z‖ ≤ (gaussianPolynomialL1Bound coefficients r : ℝ) := by
  induction coefficients with
  | nil => simp [gaussianPolynomialEval, gaussianPolynomialL1Bound]
  | cons a rest ih =>
      simp only [gaussianPolynomialEval, gaussianPolynomialL1Bound, Rat.cast_add, Rat.cast_mul,
        Rat.cast_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add (norm_gaussianInt_le_l1 a)
        (mul_le_mul hz ih (norm_nonneg _) ((norm_nonneg z).trans hz))

def gaussianPolynomialShiftedProduct (weight model : List GaussianInt) (denominator : ℕ) :
    List GaussianInt :=
  gaussianPolynomialAdd (gaussianPolynomialMul weight model) [⟨0, (denominator : ℤ)⟩]

theorem norm_gaussianPolynomial_weighted_residual_le
    (weight model : List GaussianInt) {denominator : ℕ} (hD : 0 < denominator)
    {z : ℂ} {r E : ℚ} (hz : ‖z‖ ≤ (r : ℝ))
    (hCheck : gaussianPolynomialL1Bound
        (gaussianPolynomialShiftedProduct weight model denominator) r ≤ (denominator : ℚ) * E) :
    ‖gaussianPolynomialEval weight z * (gaussianPolynomialEval model z / (denominator : ℂ)) + I‖ ≤
      (E : ℝ) := by
  have hDReal : 0 < (denominator : ℝ) := by exact_mod_cast hD
  have hDComplex : (denominator : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hCast : ((⟨0, (denominator : ℤ)⟩ : GaussianInt) : ℂ) = (denominator : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hIdentity :
      gaussianPolynomialEval weight z * (gaussianPolynomialEval model z / (denominator : ℂ)) + I =
        gaussianPolynomialEval (gaussianPolynomialShiftedProduct weight model denominator) z /
          (denominator : ℂ) := by
    rw [gaussianPolynomialShiftedProduct, gaussianPolynomialEval_add, gaussianPolynomialEval_mul]
    simp only [gaussianPolynomialEval, mul_zero, add_zero, hCast]
    field_simp
  rw [hIdentity, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hDReal).mpr
  have hReal : (gaussianPolynomialL1Bound
      (gaussianPolynomialShiftedProduct weight model denominator) r : ℝ) ≤
        (E : ℝ) * (denominator : ℝ) := by
    rw [mul_comm]
    exact_mod_cast hCheck
  exact (norm_gaussianPolynomialEval_le_l1 _ hz).trans hReal

theorem ne_zero_of_weighted_reading_budget {F P W : ℂ} {C D E : ℝ}
    (hW : ‖W‖ ≤ C) (hD : ‖W * P + I‖ ≤ D) (hE : ‖F - P‖ ≤ E)
    (hBudget : D + C * E < 1) : F ≠ 0 := by
  intro hz
  have hGap := dottie_weighted_reading_norm_le hW hD hE
  rw [hz, mul_zero, zero_add, norm_I] at hGap
  exact (not_le_of_gt hBudget) hGap

#print axioms norm_gaussianPolynomialEval_le_l1
#print axioms norm_gaussianPolynomial_weighted_residual_le
#print axioms ne_zero_of_weighted_reading_budget

end
end FieldTarget
