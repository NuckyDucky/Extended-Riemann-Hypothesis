import TurnTent

/-!
Collapse a prime power to its level m, with the factor log p in w m.
The cutoff in the finite sums depends only on the support of the tent.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse
open Real TurnStack TurnDifference Finset

def step := log 8
def ratio := exp (-step/2)

theorem step_pos : 0 < step := Real.log_pos (by norm_num)
theorem exp_step : exp step = 8 := exp_log (by norm_num)
theorem ratio_pos : 0 < ratio := exp_pos _
theorem ratio_sq : ratio^2 = 1/8 := by
  unfold ratio
  rw [sq,← exp_add,show -step/2 + -step/2 = -step by ring,exp_neg,exp_step,one_div]
theorem ratio_le : ratio ≤ 3/8 := by nlinarith [ratio_sq]

theorem margin {β : ℝ} (hb : β ≤ 1/10) : exp (step+3*β) < 24 := by
  have he := Real.add_one_le_exp (-(3*β))
  rw [exp_neg] at he
  have hh := mul_le_mul_of_nonneg_right he (exp_pos (3*β)).le
  rw [inv_mul_cancel₀ (exp_pos _).ne'] at hh
  rw [exp_add,exp_step]
  nlinarith [exp_pos (3*β)]

/-- The height at any real scale X. Only levels m ≥ 24 enter. -/
def ordinate (w : ℕ → ℝ) (β X : ℝ) : ℝ :=
  ∑ m ∈ Icc 24 ⌊X*exp β⌋₊, w m * tent (exp (-β)) (X/m)

def raw (w : ℕ → ℝ) (β x : ℝ) : ℝ :=
  exp (-|x|/2) * ordinate w β (exp |x|)

theorem cutoff_zero {β t : ℝ} (hb : β ≤ 1/10) (ht : t ≤ step+2*β) (w : ℕ → ℝ) :
    ordinate w β (exp t) = 0 := by
  have h : ⌊exp t * exp β⌋₊ < 24 := by
    have he := Nat.floor_le (show 0 ≤ exp t * exp β by positivity)
    rw [← exp_add] at he ⊢
    have h' := he.trans_lt ((exp_le_exp.mpr (show t+β ≤ step+3*β by linarith)).trans_lt (margin hb))
    exact_mod_cast h'
  simp [ordinate,Icc_eq_empty_of_lt h]

theorem at_scale {β x : ℝ} (h0 : 0 < β) (hb : β ≤ 1/10) (hx : -step ≤ x)
    (w : ℕ → ℝ) :
    exp (x/2)*raw w β x = ordinate w β (exp x) := by
  unfold raw
  rcases le_total 0 x with hh|hh
  · rw [abs_of_nonneg hh,← mul_assoc,← exp_add,show x/2 + -x/2 = 0 by ring,exp_zero,one_mul]
  · have hL := step_pos
    rw [abs_of_nonpos hh,cutoff_zero hb (by linarith : -x ≤ step+2*β),
        cutoff_zero hb (by linarith : x ≤ step+2*β),mul_zero,mul_zero]

theorem interval_sum {β : ℝ} (h0 : 0 < β) (hb : β ≤ 1/10) (x : ℝ) (w : ℕ → ℝ) :
    raw w β x =
      ∑ m ∈ Icc 24 ⌊exp |x| * exp β⌋₊, w m * (exp (-log m/2) *
        (overlap β (|x|-log m) + overlap β (-|x|-log m))) := by
  unfold raw ordinate
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm' : (24:ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
  have hm0 : 0 < (m:ℝ) := by linarith
  have hv : step+β ≤ log m :=
    (le_log_iff_exp_le hm0).mpr ((exp_le_exp.mpr (by linarith : step+β ≤ step+3*β)).trans
      ((margin hb).le.trans hm'))
  have hh := individual hv (show -step ≤ |x| by linarith [step_pos,abs_nonneg x])
  rw [exp_log hm0] at hh
  rw [← hh,← mul_assoc,mul_comm (exp (-|x|/2)),mul_assoc (w m),← mul_assoc (exp (-|x|/2)),
      ← exp_add,show -|x|/2+|x|/2=0 by ring,exp_zero,one_mul]

def heights (w : ℕ → ℝ) (β t : ℝ) (k : ℕ) := ordinate w β (k*(exp t/8))

theorem three_scales {β : ℝ} (h0 : 0 < β) (hb : β ≤ 1/10) {t : ℝ} (ht : 0 ≤ t)
    (w : ℕ → ℝ) (c : ℝ) :
    value (heights w β t) 1 = exp (t/2) * stencil ratio
      (centered (raw w β) c (t-step)) (centered (raw w β) c t)
      (centered (raw w β) c (t+step)) := by
  have hL := step_pos
  apply as_triangle (raw w β) c step t exp_step
  · rw [at_scale h0 hb (by linarith)]
    simp [heights,exp_sub,exp_step]
  · rw [at_scale h0 hb (by linarith)]
    unfold heights
    push_cast
    congr 1
    ring
  · rw [at_scale h0 hb (by linarith),exp_add,exp_step]
    unfold heights
    push_cast
    congr 1
    ring

#print axioms margin
#print axioms at_scale
#print axioms interval_sum
#print axioms three_scales
end FieldTarget.CylinderThesis.TurnPulse
