import HelixPairProduct

/-! At every dimension from three onward, the lower bound is attained
exactly at the same reduced heights as the excess bound. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


theorem excess_pos (d : ℕ) (hm : 0 < m) : 0 < excess (d+1) m :=
  (floor_positive d hm).trans_le (excess_bound _ hm)

theorem paired_sharp (d k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    excess (d+1) m = chi m * agreement (d+1+2) (3^k*m) ↔ thin m := by
  have he : excess (d+1) m =
      ∑ t ∈ m.divisors, floorCount 0 t * excess (d+1) (m/t) := by
    simp [floorCount,Nat.mem_divisors,hm.ne']
  rw [paired_excess _ _ hm h3,he,← sharp_iff 0 hm,sharp_base 0 hm,
    sum_eq_sum_iff_of_le (fun t ht => mul_le_mul_of_nonneg_right
      (excess_bound 0 (Nat.pos_of_mem_divisors ht)) (excess_pos d (div_pos' ht)).le)]
  exact forall_congr' fun t => forall_congr' fun ht =>
    mul_left_inj' (excess_pos d (div_pos' ht)).ne'

theorem paired_floor (d k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    floorCount (d+1) m ≤ chi m * agreement (d+1+2) (3^k*m) ∧
      (floorCount (d+1) m = chi m * agreement (d+1+2) (3^k*m) ↔ thin m) := by
  have h := switch_margin (d+1) hm h3
  rw [switch_eq _ hm h3,← agreement_strip _ k hm h3] at h
  refine ⟨(excess_bound _ hm).trans h,?_,?_⟩
  · intro he
    exact (sharp_iff d hm).mp (le_antisymm (excess_bound _ hm) (h.trans_eq he.symm))
  · intro ht
    exact ((sharp_iff d hm).mpr ht).trans ((paired_sharp d k hm h3).mpr ht)

#print axioms paired_sharp
#print axioms paired_floor
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
