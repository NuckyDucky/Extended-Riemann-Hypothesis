import TurnStack

/-!
The compact overlap of two intervals, and its piecewise affine expression
in multiplicative coordinates. No analytic estimate on the primes occurs.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse
open Real TurnStack TurnDifference Finset

def overlap (β v : ℝ) :=
  exp (-|v|/2) * (1-exp (-(max (β-|v|) 0)))

def tent (r z : ℝ) := max 0 (min (z-r) (1-r*z))

theorem off {β v : ℝ} (h : β ≤ |v|) : overlap β v = 0 := by
  simp [overlap,max_eq_right (sub_nonpos.mpr h)]

theorem pulse (β v : ℝ) :
    exp (v/2) * overlap β v = tent (exp (-β)) (exp v) := by
  have h0 := exp_pos (-β)
  unfold overlap tent
  rcases le_total 0 v with hv | hv
  · have h1 := Real.one_le_exp_iff.mpr hv
    rw [abs_of_nonneg hv,← mul_assoc,← exp_add,show v/2 + -v/2 = 0 by ring,
        exp_zero,one_mul,min_eq_right (by nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h1)] :
          1-exp (-β)*exp v ≤ exp v-exp (-β)),← exp_add]
    rcases le_total 0 (β-v) with h | h
    · rw [max_eq_left h,neg_sub,sub_eq_neg_add v β]
      exact (max_eq_right (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))).symm
    · rw [max_eq_right h,neg_zero,exp_zero,sub_self,max_eq_left]
      exact sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by linarith))
  · have h1 := Real.exp_le_one_iff.mpr hv
    rw [abs_of_nonpos hv,neg_neg,← mul_assoc,← exp_add,show v/2 + v/2 = v by ring,
        min_eq_left (by nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h1)] :
          exp v-exp (-β) ≤ 1-exp (-β)*exp v)]
    rcases le_total 0 (β - -v) with h | h
    · rw [max_eq_left h,mul_sub,mul_one,← exp_add,show v + -(β - -v) = -β by ring,
          max_eq_right (sub_nonneg.mpr (exp_le_exp.mpr (by linarith : -β ≤ v)))]
    · rw [max_eq_right h,neg_zero,exp_zero,sub_self,mul_zero,max_eq_left]
      exact sub_nonpos.mpr (exp_le_exp.mpr (by linarith))

/-- For v ≥ -L, no reflected prime enters if its log exceeds L+β. -/
theorem individual {β L x y : ℝ} (hy : L+β ≤ y) (hx : -L ≤ x) :
    exp (x/2) * (exp (-y/2) * (overlap β (x-y) + overlap β (-x-y))) =
      tent (exp (-β)) (exp x / exp y) := by
  have hn : β ≤ |-x-y| := by linarith [neg_le_abs (-x-y)]
  rw [off hn,add_zero,← mul_assoc,← exp_add,show x/2 + -y/2 = (x-y)/2 by ring,
    pulse,exp_sub]

def centered (P : ℝ → ℝ) (c x : ℝ) := P x - c*(exp (x/2) + exp (-x/2))

theorem center_cancel (P : ℝ → ℝ) (c L x : ℝ) :
    stencil (exp (-L/2)) (centered P c (x-L)) (centered P c x) (centered P c (x+L)) =
      stencil (exp (-L/2)) (P (x-L)) (P x) (P (x+L)) := by
  unfold centered
  have hu : exp (L/2) = (exp (-L/2))⁻¹ := by rw [neg_div,exp_neg,inv_inv]
  rw [show (x-L)/2 = -L/2+x/2 by ring,show -(x-L)/2 = -x/2+L/2 by ring,
      show (x+L)/2 = x/2+L/2 by ring,show -(x+L)/2 = -L/2 + -x/2 by ring,
      exp_add,exp_add,exp_add,exp_add,hu]
  unfold stencil
  field_simp
  ring

/-- f reads an unnormalized sum at horizontal scales 1, 8 and 64. -/
theorem as_triangle (P : ℝ → ℝ) (c L x : ℝ)
    (hL : exp L = 8) (f : ℕ → ℝ)
    (h1 : f 1 = exp ((x-L)/2)*P (x-L)) (h8 : f 8 = exp (x/2)*P x)
    (h64 : f 64 = exp ((x+L)/2)*P (x+L)) :
    value f 1 = exp (x/2) *
      stencil (exp (-L/2)) (centered P c (x-L)) (centered P c x) (centered P c (x+L)) := by
  have hq : exp (-L/2)^2 = 1/8 := by
    rw [sq,← exp_add,show -L/2 + -L/2 = -L by ring,exp_neg,hL,one_div]
  rw [center_cancel,triangle (exp (-L/2)) (exp (x/2)) 0 0 f hq (exp_pos _).ne',
      h1,h8,h64, show (x-L)/2 = -L/2+x/2 by ring,
      show (x+L)/2 = L/2+x/2 by ring,exp_add,exp_add,
      show exp (L/2) = (exp (-L/2))⁻¹ by rw [neg_div,exp_neg,inv_inv]]
  unfold stencil
  field_simp
  ring

#print axioms pulse
#print axioms individual
#print axioms center_cancel
#print axioms as_triangle
end FieldTarget.CylinderThesis.TurnPulse
