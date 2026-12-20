import HelixComplementSign

/-! The exact redistribution of both signs at all positive heights.
The 3-part controls scale. The remaining factor controls the permutation. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
variable {m : ℕ} {e : ℤ}

theorem chi_unit (h3 : ¬3 ∣ m) : chi m = 1 ∨ chi m = -1 := by
  have h := mt (chi_zero m).mp h3
  unfold chi at *
  split_ifs <;> omega

theorem factor_swap (d k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) (he : e = 1 ∨ e = -1) :
    ∑ t ∈ factorsOfSign m (chi m * e), equalCount d (3*(3^k*m/t)) =
      bin d k * ∑ t ∈ factorsOfSign m e, equalCount d (3*t) := by
  have hchi := chi_unit h3
  have hx : chi m * e = 1 ∨ chi m * e = -1 := by
    rcases hchi with h|h <;> rw [h] <;> omega
  have h2 : chi m * (chi m * e) = e := by
    rcases hchi with h|h <;> rw [h] <;> ring
  rw [mul_sum]
  refine sum_bij' (fun t _ => m/t) (fun t _ => m/t) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have hh := complement_mem hm hx ht
    rwa [h2] at hh
  · exact fun t ht => complement_mem hm he ht
  · exact fun _ ht => complement_twice ht
  · exact fun _ ht => complement_twice ht
  · intro t ht
    have hd := (mem_filter.mp ht).1
    have htd := (Nat.mem_divisors.mp hd).1
    have hh : ¬3 ∣ m/t := fun hh => h3 (dvd_trans hh ⟨t,(Nat.div_mul_cancel htd).symm⟩)
    rw [Nat.mul_div_assoc _ htd,floor_scale d k (div_pos' hd) hh]

theorem redistribute_marks (d k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) (he : e = 1 ∨ e = -1) :
    (subsetMarks d (3^k*m) (tone (chi m * e))).ncard =
      bin d k * (rawMarks d (3^k*m) (tone e)).ncard := by
  have hx : chi m * e = 1 ∨ chi m * e = -1 := by
    rcases chi_unit h3 with h|h <;> rw [h] <;> omega
  rw [residual_sum _ (by positivity) hx,origin_sum _ (by positivity) he,
    sign_without_three _ hm hx,sign_without_three _ hm he,factor_swap d k hm h3 he]

theorem redistribute {ps : List ℕ} (hi : independent ps) (k : ℕ)
    (hm : 0 < m) (h3 : ¬3 ∣ m) (he : e = 1 ∨ e = -1) :
    (shade ps (3^k*m) (tone (chi m * e))).ncard =
      bin ps.length k * (firstSet ps (3^k*m) (tone e)).ncard := by
  rw [shade_count hi (by positivity),first_count hi (by positivity),
    redistribute_marks _ k hm h3 he]

#print axioms factor_swap
#print axioms redistribute
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
