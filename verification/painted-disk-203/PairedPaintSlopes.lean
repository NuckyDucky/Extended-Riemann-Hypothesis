import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparing the center residuals of two affine paints with slopes b ± 2h. -/

namespace FieldTarget.PaintedDisk

open Complex
open scoped ComplexConjugate

/-- If d is the full center slope minus the base slope, the minus paint has
residual d+2h and the plus paint has residual d-2h. -/
theorem paired_residual_sq_difference (d h : ℂ) :
    ‖d + 2 * h‖ ^ 2 - ‖d - 2 * h‖ ^ 2 = 8 * (d * conj h).re := by
  rw [Complex.sq_norm, Complex.sq_norm]
  rw [show (2 : ℂ) = 1 + 1 by norm_num]
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
    one_re, one_im, conj_re, conj_im]
  ring

/-- The sign selects the better center residual. Zero gives a tie. -/
theorem paired_residual_compare (d h : ℂ) :
    (‖d + 2 * h‖ < ‖d - 2 * h‖ ↔ (d * conj h).re < 0) ∧
    (‖d - 2 * h‖ < ‖d + 2 * h‖ ↔ 0 < (d * conj h).re) ∧
    (‖d + 2 * h‖ = ‖d - 2 * h‖ ↔ (d * conj h).re = 0) := by
  have compare_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a ^ 2 < b ^ 2 ↔ a < b := by
    rw [sq_lt_sq, abs_of_nonneg ha, abs_of_nonneg hb]
  have eq_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a ^ 2 = b ^ 2 ↔ a = b := by
    constructor
    · intro hEq
      have h₁ : ¬ a < b := by intro h; have := (compare_sq ha hb).mpr h; linarith
      have h₂ : ¬ b < a := by intro h; have := (compare_sq hb ha).mpr h; linarith
      exact le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁)
    · intro h
      rw [h]
  rw [← compare_sq (norm_nonneg _) (norm_nonneg _),
    ← compare_sq (norm_nonneg _) (norm_nonneg _),
    ← eq_sq (norm_nonneg _) (norm_nonneg _)]
  have hDiff := paired_residual_sq_difference d h
  constructor
  · constructor <;> intro hSign <;> linarith
  constructor
  · constructor <;> intro hSign <;> linarith
  · constructor <;> intro hSign <;> linarith

/-- At height 203 the rounded base is 1/4 + (13/2)i. The stored center
rectangle implies that the minus paint has the smaller center residual. -/
theorem paired_residual_h203 {s : ℂ}
    (hRe : 3787 / 10000 ≤ s.re) (hIm : 148086 / 10000 ≤ s.im) :
    let d := s - (⟨1 / 4, 13 / 2⟩ : ℂ)
    let h : ℂ := ⟨-9 / 8, -5 / 8⟩
    ‖d + 2 * h‖ < ‖d - 2 * h‖ := by
  dsimp only
  apply (paired_residual_compare _ _).1.mpr
  simp only [mul_re, sub_re, sub_im, conj_re, conj_im]
  linarith

/-- At height 204 the independently rounded base is (283 + 767i)/8. The
held-out center rectangle implies that the plus paint has the smaller residual. -/
theorem paired_residual_h204 {s : ℂ}
    (hRe : s.re ≤ 355384 / 10000) (hIm : s.im ≤ 952348 / 10000) :
    let d := s - (⟨283 / 8, 767 / 8⟩ : ℂ)
    let h : ℂ := ⟨-9 / 8, -5 / 8⟩
    ‖d - 2 * h‖ < ‖d + 2 * h‖ := by
  dsimp only
  apply (paired_residual_compare _ _).2.1.mpr
  simp only [mul_re, sub_re, sub_im, conj_re, conj_im]
  linarith

#print axioms paired_residual_sq_difference
#print axioms paired_residual_compare
#print axioms paired_residual_h203
#print axioms paired_residual_h204

end FieldTarget.PaintedDisk
