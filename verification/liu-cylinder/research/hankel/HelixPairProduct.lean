import HelixSwitchLaw
import HelixSharp

/-! Two more axes turn the signed agreement margin into the divisor
convolution of two residual excesses. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


theorem turn_product (d : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    chi m * switchCount (d+2) m = (tilt 0 * tilt d) m := by
  induction d generalizing m with
  | zero =>
    rw [fixed_square hm h3,switchCount,switchCount,switchCount,tilt,pow_two]
    have hs : turnChar * (turnChar * ((zeta : ArithmeticFunction ℤ) * zeta)) =
        (turnChar * zeta) * (turnChar * zeta) := by ac_rfl
    rw [hs]
  | succ d ih =>
    rw [show d+1+2 = d+2+1 by omega,signed_switch_step _ h3,
      show tilt (d+1) = tilt d * zeta from rfl,← mul_assoc,coe_mul_zeta_apply]
    exact sum_congr rfl fun _ ht => ih (Nat.pos_of_mem_divisors ht)
      (fun h => h3 (dvd_trans h (Nat.mem_divisors.mp ht).1))

theorem paired_excess (d k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    chi m * agreement (d+2) (3^k*m) =
      ∑ t ∈ m.divisors, excess 0 t * excess d (m/t) := by
  rw [agreement_strip _ _ hm h3,← switch_eq _ hm h3,turn_product _ hm h3,
    divisor_product]
  exact sum_congr rfl fun _ ht => by rw [tilt_eq _ (Nat.pos_of_mem_divisors ht),
    tilt_eq _ (div_pos' ht)]

#print axioms turn_product
#print axioms paired_excess
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
