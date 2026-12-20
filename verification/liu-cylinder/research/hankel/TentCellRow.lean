import TentCell

/-!
The full contribution of a prime hidden between two sample points and
the exact integral of an arbitrary finite weighted row of prime tents.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Cell
open Real MeasureTheory

private theorem scaled (z d x : ℝ) (hz' : z ≤ 1) (hx : 0 < x)
    (hd : 0 ≤ d) :
    (d*x ≤ z →
      2*sqPlus (z*d*x-1)/x - (1+z^2)*(2*sqPlus (d*x-1)/x) +
        2*sqPlus (d*x-z)/x = 0) ∧
    (1 ≤ z*d*x →
      2*sqPlus (z*d*x-1)/x - (1+z^2)*(2*sqPlus (d*x-1)/x) +
        2*sqPlus (d*x-z)/x = 4*(1-z)^2*d) := by
  have hx' : z*d*x ≤ d*x := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hd hx.le) hz'
  unfold sqPlus
  constructor
  · intro h
    simp only [max_eq_left (sub_nonpos.mpr h),
      max_eq_left (sub_nonpos.mpr (h.trans hz')),
      max_eq_left (sub_nonpos.mpr ((hx'.trans h).trans hz'))]
    ring
  · intro h
    rw [max_eq_right (sub_nonneg.mpr h),
      max_eq_right (sub_nonneg.mpr (h.trans hx')),
      max_eq_right (sub_nonneg.mpr (hz'.trans (h.trans hx')))]
    field_simp
    ring

theorem full_tent {r p u v : ℝ} (hr : 0 < r) (h1 : r ≤ 1) (hp : 0 < p)
    (hu : √(1/p) * exp (u/2) ≤ √r) (hv : 1 ≤ √r * √(1/p) * exp (v/2)) :
    (∫ t in u..v, tent r (exp t/p) / exp (t/2)) = 4*(1-√r)^2/√p := by
  have hz : √r ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
  have hx := (scaled (√r) (√(1/p)) (exp (u/2)) hz
    (exp_pos _) (sqrt_nonneg _)).1 hu
  have hy := (scaled (√r) (√(1/p)) (exp (v/2)) hz
    (exp_pos _) (sqrt_nonneg _)).2 hv
  rw [Real.sq_sqrt hr.le] at hx hy
  have he : √(r/p) = √r * √(1/p) := by
    rw [← Real.sqrt_mul hr.le, mul_one_div]
  rw [cell_integral hr h1 hp]
  unfold primitive gate
  rw [he,hx,hy,sub_zero, Real.sqrt_div zero_le_one,Real.sqrt_one,mul_one_div]

theorem row_integral (S : Finset ℕ) (w : ℕ → ℝ) (hs : ∀ p ∈ S, 0 < p)
    {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) (u v : ℝ) :
    (∫ t in u..v, Smooth.compactRow S w r (exp t) / exp (t/2)) =
      ∑ p ∈ S, w p * (primitive r p v - primitive r p u) := by
  have hi : ∀ p ∈ S, IntervalIntegrable
      (fun t : ℝ => w p * (tent r (exp t/p) / exp (t/2))) volume u v := by
    intro p _
    have ht : Continuous (fun t : ℝ => tent r (exp t/p)) := by
      unfold tent
      fun_prop
    have he : Continuous (fun t : ℝ => exp (t/2)) := by fun_prop
    exact (continuous_const.mul (ht.div he fun _ => (exp_pos _).ne')).intervalIntegrable _ _
  have hf (t : ℝ) : Smooth.compactRow S w r (exp t) / exp (t/2) =
      ∑ p ∈ S, w p * (tent r (exp t/p) / exp (t/2)) := by
    simp only [Smooth.compactRow,Finset.sum_div,mul_div_assoc]
  simp_rw [hf]
  rw [intervalIntegral.integral_finsetSum hi]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hs p hp
  rw [intervalIntegral.integral_const_mul,cell_integral hr h1 hp']

#print axioms full_tent
#print axioms row_integral
end FieldTarget.CylinderThesis.TurnPulse.Cell
