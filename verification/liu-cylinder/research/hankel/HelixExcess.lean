import HelixTint

/-! Positive grids minus negative grids, counted at every positive half-height. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
variable {N : ℕ}

def excess (d N : ℕ) : ℤ :=
  ((subsetMarks d N (0 < ·)).ncard : ℤ) - (subsetMarks d N (· < 0)).ncard

theorem excess_read {ps : List ℕ} (hi : independent ps) (hN : 0 < N) :
    ((shade ps N (0 < ·)).ncard : ℤ) - (shade ps N (· < 0)).ncard = excess ps.length N := by
  rw [shade_count hi hN,shade_count hi hN,excess]

theorem excess_zero (hN : 0 < N) :
    excess 0 N = ∑ c ∈ N.divisors, chi c := by
  rw [excess,tint_base hN (0 < ·) (lt_irrefl _) (fun a z ha => mul_pos_iff_of_pos_left ha),
    tint_base hN (· < 0) (lt_irrefl _) (fun a z ha => by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ ha : a*z < a*0 ↔ z < 0))]
  simp only [← Finset.sum_boole,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  unfold chi
  split_ifs <;> norm_num <;> omega

theorem excess_step (d : ℕ) (hN : 0 < N) :
    excess (d+1) N = ∑ t ∈ N.divisors, excess d t := by
  rw [excess,tint_step d hN,tint_step d hN,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  rfl

#print axioms excess_read
#print axioms excess_zero
#print axioms excess_step
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
