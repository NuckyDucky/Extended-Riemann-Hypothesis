import TurnWindow

/-!
The identity-label experiment of Liu, hexagon 2612.02665v2 §§9 and 12.
The finite ordinate here is the project's existing TurnPulse.ordinate.
All conclusions are finite identities or follow from stated inequalities.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Pair
open Real Finset

/-- A weighted cylinder depth. In the application w m = log m on split primes. -/
def depth (w : ℕ → ℝ) (s : Finset ℕ) (Y : ℝ) : ℝ :=
  ∑ m ∈ s, w m * max 0 (Y / (m : ℝ) - 1)

/-- The identity is pointwise, including the three boundary positions. -/
theorem tent_of_depth {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (z : ℝ) :
    tent r z = max 0 (r*z-1) - (1+r) * max 0 (z-1) + max 0 (z-r) := by
  unfold tent
  by_cases hz : z ≤ 1
  · have h : r*z ≤ r := by simpa using mul_le_mul_of_nonneg_left hz hr.le
    rw [min_eq_left (by linarith : z-r ≤ 1-r*z),
      max_eq_left (by linarith : r*z-1 ≤ 0),max_eq_left (by linarith : z-1 ≤ 0)]
    ring
  · have h : r ≤ r*z := by simpa using mul_le_mul_of_nonneg_left (le_of_not_ge hz) hr.le
    rw [min_eq_right (by linarith : 1-r*z ≤ z-r),
      max_eq_right (by linarith : 0 ≤ z-1),max_eq_right (by linarith : 0 ≤ z-r)]
    rcases le_total (r*z) 1 with h'|h'
    · rw [max_eq_left (by linarith : r*z-1 ≤ 0),
        max_eq_right (by linarith : 0 ≤ 1-r*z)]
      ring
    · rw [max_eq_right (by linarith : 0 ≤ r*z-1),
        max_eq_left (by linarith : 1-r*z ≤ 0)]
      ring

theorem three_depths (w : ℕ → ℝ) (s : Finset ℕ) (X : ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    (∑ m ∈ s, w m * tent r (X / (m : ℝ))) =
      depth w s (r*X) - (1+r) * depth w s X + r * depth w s (X/r) := by
  unfold depth
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hx : max 0 (X / (m : ℝ) - r) =
      r * max 0 (X / r / (m : ℝ) - 1) := by
    rw [mul_max_of_nonneg _ _ hr.le,mul_zero,mul_sub,← mul_div_assoc,
        mul_div_cancel₀ X hr.ne',mul_one]
  rw [tent_of_depth hr hr1,hx,mul_div_assoc r X]
  ring

theorem cylinder_reading (w : ℕ → ℝ) (X : ℝ) {β : ℝ} (hb : 0 ≤ β) :
    let s := Icc 24 ⌊X*exp β⌋₊
    let r := exp (-β)
    ordinate w β X =
      depth w s (r*X) - (1+r) * depth w s X + r * depth w s (X/r) := by
  exact three_depths w _ X (exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb))

/-- A two-interval test with height h in the late interval and unit height at zero. -/
def energy (t h : ℝ) := 1^2 * exp (-(0:ℝ)) + h^2 * exp (-t)

theorem unit_projection (t : ℝ) : exp (t/2) * exp (-t/2) = 1 := by
  rw [← exp_add,show t/2 + -t/2 = 0 by ring,exp_zero]

theorem energy_two (t : ℝ) : energy t (exp (t/2)) = 2 := by
  unfold energy
  rw [sq (exp _),← exp_add,← exp_add,show t/2+t/2 + -t = 0 by ring,exp_zero]
  norm_num

theorem contact (β t u : ℝ) :
    exp (-t/2) * tent (exp (-β)) (exp t / exp u) =
      exp (-u/2) * overlap β (t-u) := by
  rw [← exp_sub,← pulse,← mul_assoc,← exp_add]
  congr 2
  ring

/-- An orthogonal turn draws the two normalized heights on the cylinder. -/
theorem visible_energy (θ : ℝ) :
    (cos θ - sin θ)^2 + (sin θ + cos θ)^2 = (2:ℝ) := by
  nlinarith only [sin_sq_add_cos_sq θ]

theorem project_back (θ : ℝ) :
    let x := cos θ - sin θ
    let y := sin θ + cos θ
    x * cos θ + y * sin θ = 1 ∧ y * cos θ - x * sin θ = 1 := by
  dsimp only
  constructor <;> nlinarith only [sin_sq_add_cos_sq θ]

/-- If P is a first-power sum, Q is the rest of the nonnegative correlation.
The main term uses b = β (1-exp(-β))/6. -/
theorem two_interval_upper {P Q C b t : ℝ} (hQ : 0 ≤ Q)
    (h : P + Q - b * ((1+exp (-t/2))*(1+exp (t/2))) ≤ C * energy t (exp (t/2))) :
    P - b * exp (t/2) ≤ 2*C + b * (2+exp (-t/2)) := by
  have hm : (1+exp (-t/2))*(1+exp (t/2)) =
      2 + exp (-t/2) + exp (t/2) := by
    nlinarith only [unit_projection t]
  rw [hm,energy_two] at h
  linarith

#print axioms cylinder_reading
#print axioms unit_projection
#print axioms energy_two
#print axioms visible_energy
#print axioms project_back
#print axioms contact
#print axioms two_interval_upper
end FieldTarget.CylinderThesis.TurnPulse.Pair
