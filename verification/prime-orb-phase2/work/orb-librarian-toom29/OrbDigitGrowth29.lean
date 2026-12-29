import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Division-free integer bounds for ordinary centered digits. -/
namespace PrimeOrb.DigitPolynomial29
open Finset

theorem second_order {R : ℤ} (hR : 0 ≤ R) (j : ℕ) :
    (R^2 + 2*(j:ℤ)*R + 2*(j:ℤ)*((j:ℤ)-1))*R^j ≤ R^2*(R+2)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_right ih (by omega : 0 ≤ R+2)
    have hj : 0 ≤ (j:ℤ)*((j:ℤ)-1) := by
      cases j with
      | zero => simp
      | succ j => exact mul_nonneg (by positivity) (by omega)
    rw [Nat.cast_succ, pow_succ R j, pow_succ (R+2) j]
    linarith only [h, mul_nonneg hj (pow_nonneg hR j)]

/-- k=d−1. The estimate holds already from k=6, without any dyadic hypothesis. -/
theorem centered_growth {k : ℕ} (hk : 6 ≤ k) {R : ℤ} (hR : R = 2*(k:ℤ)) :
    2*(R+1)*R^k ≤ (R-1)*(R+2)^k := by
  have hr : 0 < R := by omega
  have h := mul_le_mul_of_nonneg_left (second_order hr.le k) (by omega : 0 ≤ R-1)
  have he : 2*(R+1)*R^2 ≤
      (R-1)*(R^2 + 2*(k:ℤ)*R + 2*(k:ℤ)*((k:ℤ)-1)) := by
    subst R
    have hp : 0 ≤ 2*(k:ℤ)^2-11*(k:ℤ)+1 := by
      nlinarith [mul_nonneg (Int.natCast_nonneg k) (by omega : 0 ≤ (k:ℤ)-6)]
    linarith only [mul_nonneg (Int.natCast_nonneg k) hp]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < R^2)).mp
  linarith only [h, mul_le_mul_of_nonneg_right he (pow_nonneg hr.le k)]

/-- A leading bound L and remaining bounds 2L give height ≤ L(2d)^k/2.
This form applies even when L=1 without any truncated division. -/
theorem centered_sum {k : ℕ} (hk : 6 ≤ k) {R : ℤ} (hR : R = 2*(k:ℤ))
    {L : ℤ} (hL : 0 ≤ L) :
    2*(L*R^k + 2*L*(∑ j ∈ range k, R^j)) ≤ L*(R+2)^k := by
  apply (mul_le_mul_iff_left₀ (by omega : 0 < R-1)).mp
  have hg := congrArg (fun a : ℤ => L*a) (geom_sum_mul R k)
  linarith only [hg, mul_le_mul_of_nonneg_left (centered_growth hk hR) hL, hL]

#print axioms second_order
#print axioms centered_growth
#print axioms centered_sum
end PrimeOrb.DigitPolynomial29
