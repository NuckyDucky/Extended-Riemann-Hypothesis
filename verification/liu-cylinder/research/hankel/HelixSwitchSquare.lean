import HelixSwitchReduce

/-! The first two dimensions. One axis yields the residual excess on the
reduced height. Two axes yield the Dirichlet square of the zero-axis excess. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}

theorem switch_one (hm : 0 < m) : switchCount 1 m = excess 1 m := by
  rw [← tilt_eq _ hm,switchCount,switchCount,tilt,tilt,pow_two,mul_assoc]

theorem switch_square (_hm : 0 < m) :
    switchCount 2 m = ∑ t ∈ m.divisors, excess 0 t * excess 0 (m/t) := by
  have hs : switchCount 2 = tilt 0 * tilt 0 := by
    rw [switchCount,switchCount,switchCount,tilt,pow_two]
    ac_rfl
  rw [hs,divisor_product]
  exact sum_congr rfl fun _ ht => by rw [tilt_eq _ (Nat.pos_of_mem_divisors ht),
    tilt_eq _ (div_pos' ht)]

theorem switch_lower (hm : 0 < m) : excess 0 m ≤ switchCount 2 m := by
  rw [switch_square hm]
  have hl := single_le_sum
    (f := fun t => excess 0 t * excess 0 (m/t))
    (fun _ ht => mul_nonneg (base_nonneg (Nat.pos_of_mem_divisors ht)) (base_nonneg (div_pos' ht)))
    (Nat.one_mem_divisors.mpr hm.ne')
  have h1 : excess 0 1 = 1 := by simp [excess_zero (by decide : 0 < 1),chi]
  simpa only [h1,Nat.div_one,one_mul] using hl

theorem turn_complement (h3 : ¬3 ∣ m) (ht : t ∈ m.divisors) :
    chi m * chi t = chi (m/t) := by
  have eq := congrArg chi (Nat.div_mul_cancel (Nat.mem_divisors.mp ht).1)
  have hu := chi_unit (show ¬3 ∣ t from fun h =>
    h3 (dvd_trans h (Nat.mem_divisors.mp ht).1))
  rw [chi_mul] at eq
  rw [← eq]
  rcases hu with hh|hh <;> rw [hh] <;> ring

theorem fixed_base (hm : 0 < m) (h3 : ¬3 ∣ m) :
    chi m * excess 0 m = excess 0 m := by
  rw [excess_zero hm,mul_sum]
  calc
    _ = ∑ t ∈ m.divisors, chi (m/t) := sum_congr rfl fun _ ht => turn_complement h3 ht
    _ = _ := Nat.sum_div_divisors m chi

theorem fixed_square (hm : 0 < m) (h3 : ¬3 ∣ m) :
    chi m * switchCount 2 m = switchCount 2 m := by
  rw [switch_square hm,mul_sum]
  apply sum_congr rfl
  intro t ht
  have eq := congrArg chi (Nat.div_mul_cancel (Nat.mem_divisors.mp ht).1)
  rw [chi_mul] at eq
  have hc : ¬3 ∣ t := fun h => h3 (dvd_trans h (Nat.mem_divisors.mp ht).1)
  rw [← eq,mul_comm (chi (m/t)),mul_mul_mul_comm,
      fixed_base (Nat.pos_of_mem_divisors ht) hc,fixed_base (div_pos' ht) (unit_quotient h3 ht)]

#print axioms switch_one
#print axioms switch_square
#print axioms switch_lower
#print axioms fixed_square
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
