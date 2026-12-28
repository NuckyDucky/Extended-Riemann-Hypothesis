import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hinge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Axis

/-! The cost of enlarging the negative intercept is bounded uniformly in the scale. -/
namespace OrbArithmetic
open Real
noncomputable section

lemma log_gap {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c) (h : y ≤ x + c*x) :
    log (1 / (1-exp (-x))) - log (1 / (1-exp (-y))) ≤ log (1+c) := by
  have hs : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have ht : 0 < 1 - exp (-y) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hm : x*exp (-x) ≤ 1 - exp (-x) := by
    have := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at this
    linarith
  have hk : 1 - exp (-y) ≤ (1+c)*(1-exp (-x)) := by
    have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos (-x)).le
    rw [← exp_add,show x-y + -x = -y by ring] at h1
    linarith only [h1,mul_le_mul_of_nonneg_right h (exp_pos (-x)).le,
      mul_le_mul_of_nonneg_left hm hc]
  rw [← log_div (by positivity) (by positivity),one_div,one_div,inv_div_inv]
  exact log_le_log (by positivity) ((div_le_iff₀ hs).mpr hk)

theorem wire_gap {a A b t D c : ℝ} (ha : 0 < a) (hA : 0 ≤ A)
    (hb : 0 < b) (ht : 0 < t) (hD : 0 < D) (hc : 0 ≤ c) (h : A ≤ c*b) :
    D * log (1 / (1 - exp ((-a-b) / t / D))) -
    D * log (1 / (1 - exp ((-A-b) / t / D))) ≤ D*c := by
  rw [← mul_sub,show (-a-b)/t/D = -((a+b)/t/D) by ring,
    show (-A-b)/t/D = -((A+b)/t/D) by ring]
  refine mul_le_mul_of_nonneg_left ((log_gap (by positivity) (by positivity) hc ?_).trans ?_) hD.le
  · field_simp
    nlinarith
  · linarith only [log_le_sub_one_of_pos (show 0 < 1+c by positivity)]

#print axioms wire_gap
end
end OrbArithmetic
