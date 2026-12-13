import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Encoding weighted prime data in an integer determinant

The diagonal stores prime powers. A single integer precision suffices
for the whole finite sample. Rounding is done on the exponents.
-/
namespace FieldTarget.PrimePairs.CylinderDet
open Finset Real
open scoped Classical
noncomputable section

def table (S : Finset Nat.Primes) (a : Nat.Primes → ℕ) : Matrix S S ℤ :=
  Matrix.diagonal fun p : S => (p.val.val : ℤ) ^ a p.val

theorem det_product (S : Finset Nat.Primes) (a : Nat.Primes → ℕ) :
    (table S a).det = ∏ p ∈ S, (p.val : ℤ) ^ a p := by
  rw [table, Matrix.det_diagonal]
  exact Finset.prod_subtype S (p := fun p => p ∈ S) (by simp)
    (fun p => (p.val : ℤ) ^ a p) |>.symm

theorem det_pos (S : Finset Nat.Primes) (a : Nat.Primes → ℕ) :
    0 < (table S a).det := by
  rw [det_product]
  exact Finset.prod_pos fun p _ => pow_pos (Int.natCast_pos.mpr p.property.pos) _

theorem det_dvd {S : Finset Nat.Primes} (a : Nat.Primes → ℕ)
    {p : Nat.Primes} (hp : p ∈ S) : (p.val : ℤ) ^ a p ∣ (table S a).det := by
  rw [det_product]
  exact Finset.dvd_prod_of_mem (fun p => (p.val : ℤ) ^ a p) hp

def bill (S : Finset Nat.Primes) (a : Nat.Primes → ℕ) : ℝ :=
  log ((table S a).det : ℝ)

theorem bill_eq (S : Finset Nat.Primes) (a : Nat.Primes → ℕ) :
    bill S a = ∑ p ∈ S, (a p : ℝ) * log p.val := by
  rw [bill, det_product, Int.cast_prod, Real.log_prod]
  · simp only [Int.cast_pow, Int.cast_natCast, Real.log_pow]
  · intro p _
    rw [Int.cast_pow, Int.cast_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)

def low (x : Nat.Primes → ℝ) (n : ℕ) (p : Nat.Primes) := ⌊n * x p⌋₊
def high (x : Nat.Primes → ℝ) (n : ℕ) (p : Nat.Primes) := ⌈n * x p⌉₊

def total (S : Finset Nat.Primes) (x : Nat.Primes → ℝ) : ℝ :=
  ∑ p ∈ S, x p * log p.val

def errorMass (S : Finset Nat.Primes) : ℝ := ∑ p ∈ S, log p.val

/-- Even when all fractional parts point the same way, the gap costs
at most one log per prime over the entire finite sample. -/
theorem sandwich (S : Finset Nat.Primes) (x : Nat.Primes → ℝ)
    (hx : ∀ p ∈ S, 0 ≤ x p) (n : ℕ) :
    bill S (low x n) ≤ n * total S x ∧ n * total S x ≤ bill S (high x n) ∧
    bill S (high x n) - bill S (low x n) ≤ errorMass S := by
  rw [bill_eq, bill_eq, total, mul_sum, ← sum_sub_distrib]
  have hp (p : Nat.Primes) : 0 ≤ log p.val :=
    log_nonneg (by exact_mod_cast p.property.one_lt.le)
  refine ⟨sum_le_sum fun p h => ?_,sum_le_sum fun p _ => ?_,sum_le_sum fun p _ => ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hx p h))) (hp p)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (hp p)
  · have h : high x n p ≤ low x n p + 1 :=
      Nat.ceil_le.mpr (by rw [Nat.cast_add,Nat.cast_one]; exact (Nat.lt_floor_add_one _).le)
    have h' : (high x n p : ℝ) ≤ low x n p + 1 := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h' (hp p)]

end
end FieldTarget.PrimePairs.CylinderDet

#print axioms FieldTarget.PrimePairs.CylinderDet.det_product
#print axioms FieldTarget.PrimePairs.CylinderDet.det_pos
#print axioms FieldTarget.PrimePairs.CylinderDet.det_dvd
#print axioms FieldTarget.PrimePairs.CylinderDet.bill_eq
#print axioms FieldTarget.PrimePairs.CylinderDet.sandwich
