import Discriminant23ClassLogDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace FieldTarget

open Complex MeasureTheory

noncomputable section

/-- The absolutely convergent arithmetic majorant on the line of real part two. -/
def discriminant23ExteriorArithmeticBudget : ℝ :=
  ∑' n, ‖LSeries.term discriminant23FullLogDerivCoeff 2 n‖

/-- The same constant bounds the actual arithmetic logarithmic derivative at
every height throughout the half-plane of real parts at least two. -/
theorem discriminant23_exterior_arithmetic_uniform {w : ℂ} (hw : 2 ≤ w.re) :
    ‖logDeriv discriminant23ClassFactor w‖ ≤ discriminant23ExteriorArithmeticBudget := by
  have hw' := discriminant23_classFactor_rationalLogDeriv_hasSum (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hw)
  have h2 := discriminant23_classFactor_rationalLogDeriv_hasSum (w := (2 : ℂ)) (by norm_num)
  calc
    ‖logDeriv discriminant23ClassFactor w‖ = ‖∑' n, LSeries.term discriminant23FullLogDerivCoeff w n‖ :=
      congrArg norm hw'.tsum_eq.symm
    _ ≤ ∑' n, ‖LSeries.term discriminant23FullLogDerivCoeff w n‖ :=
      norm_tsum_le_tsum_norm hw'.summable.norm
    _ ≤ discriminant23ExteriorArithmeticBudget :=
      Summable.tsum_le_tsum
        (LSeries.norm_term_le_of_re_le_re _ (by simpa using! hw : (2 : ℂ).re ≤ w.re))
        hw'.summable.norm h2.summable.norm

/-- Integrating a bound for the right edge gives a half-turn allowance for
both reflected vertical edges whenever width times speed is at most π/2. -/
theorem reflected_vertical_half_turn (v : ℝ → ℝ) (a b M : ℝ) (hab : a ≤ b)
    (hv : IntervalIntegrable (fun t ↦ max (v t) 0) volume a b)
    (hM : ∀ t ∈ Set.Icc a b, max (v t) 0 ≤ M)
    (hwidth : (b-a)*M ≤ Real.pi/2) :
    (∫ t in a..b, max (v t) 0) / Real.pi ≤ 1/2 := by
  apply (div_le_iff₀ Real.pi_pos).mpr
  have hi := intervalIntegral.integral_mono_on hab hv
    (intervalIntegrable_const (c := M)) hM
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith only [hi, hwidth]

end
end FieldTarget

#print axioms FieldTarget.discriminant23_exterior_arithmetic_uniform
#print axioms FieldTarget.reflected_vertical_half_turn
