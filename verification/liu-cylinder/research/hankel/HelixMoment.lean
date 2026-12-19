import HelixReadSum
import HelixTriple
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! All positive moments of the residual. Raising a turn to an even power
leaves only the active indicator, while odd powers retain its sign. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N m : ℕ}

def coreMoment (m : ℕ) : ArithmeticFunction ℤ :=
  turnChar.ppow m * (ArithmeticFunction.pow m : ArithmeticFunction ℤ)

def amplified (d m : ℕ) : ArithmeticFunction ℤ :=
  coreMoment m * (zeta : ArithmeticFunction ℤ) ^ d

theorem core_mult (m : ℕ) : (coreMoment m).IsMultiplicative := by
  have hc : turnChar.IsMultiplicative := ⟨by decide,fun {_ _} _ => chi_mul _ _⟩
  exact hc.ppow.mul isMultiplicative_pow.natCast

theorem core_expand (hm : 0 < m) (N : ℕ) :
    coreMoment m N = ∑ c ∈ N.divisors, chi c ^ m * ((N/c:ℕ):ℤ)^m := by
  rw [coreMoment,divisor_product]
  apply sum_congr rfl
  intro c _
  rw [ppow_apply hm,natCoe_apply,ArithmeticFunction.pow_apply,ite_eq_right (by simp [hm.ne']),
    Nat.cast_pow]
  rfl

theorem mark_moment (d : ℕ) (hm : 0 < m) (hN : 0 < N) :
    markSum (· ^ m) d N = 2^m * amplified d m N := by
  induction d generalizing N with
  | zero =>
    rw [mark_base (fun x : ℤ => x ^ m) (zero_pow hm.ne') hN,amplified,pow_zero,mul_one,core_expand hm,
      Finset.mul_sum]
    apply sum_congr rfl
    intro c _
    rw [mul_pow,mul_pow]
    ring
  | succ d ih =>
    rw [mark_rec _ d hN,amplified,pow_succ,← mul_assoc,coe_mul_zeta_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ ht => ih (Nat.pos_of_mem_divisors ht)

theorem grid_moment {ps : List ℕ} (hi : independent ps) (hm : 0 < m) (hN : 0 < N) :
    readSum (· ^ m) ps N = 2^m * amplified ps.length m N := by
  rw [read_mark _ hi hN,mark_moment _ hm hN]

#print axioms core_mult
#print axioms core_expand
#print axioms mark_moment
#print axioms grid_moment
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
