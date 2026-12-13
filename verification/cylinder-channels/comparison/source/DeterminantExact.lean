import DeterminantBand
import Mathlib.Tactic.FieldSimp

/-! # Exact integral multiplicities on a finite prime sample

One denominator, chosen before the Frobenius element, clears every local
factor. The exponents can be formed from natural-number arithmetic on
the place degrees. Rounding in either direction yields these same counts.
-/

namespace FieldTarget.PrimePairs.CylinderDet

open DeterminantBudget
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

noncomputable section

variable {K : Type} [Field K] [NumberField K]

def degreeSum (g : Gal(K/ℚ)) (p : Nat.Primes) : ℕ :=
  ∑ v ∈ frobPlaces g p, v.place.deg

theorem degreeSum_cast (g : Gal(K/ℚ)) (p : Nat.Primes) :
    (degreeSum g p : ℝ) = Module.finrank ℚ K * mass g p := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  simp only [degreeSum, mass, Place.weight, Nat.cast_sum, Finset.mul_sum, mul_div_cancel₀ _ hd]

def precision (L : Type) [Field L] [NumberField L] (Q : ℕ) : ℕ :=
  Module.finrank ℚ L * Q

theorem precision_pos (L : Type) [Field L] [NumberField L] {Q : ℕ} (hQ : 0 < Q) :
    0 < precision L Q :=
  Nat.mul_pos Module.finrank_pos hQ

def count (Q : ℕ) (g : Gal(K/ℚ)) (p : Nat.Primes) : ℕ :=
  degreeSum g p * (p.val - 1) * (Q / p.val ^ 2)

theorem count_cast (g : Gal(K/ℚ)) (p : Nat.Primes) {Q : ℕ} (h : p.val ^ 2 ∣ Q) :
    (count Q g p : ℝ) = precision K Q * localFactor g p := by
  have hQ : (Q : ℝ) = (p.val : ℝ) ^ 2 * ((Q / p.val ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' h).symm
  have hp : (p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  rw [count, precision, localFactor, Nat.cast_mul, Nat.cast_mul, degreeSum_cast,
    Nat.cast_sub p.property.one_lt.le, Nat.cast_one, Nat.cast_mul, hQ]
  field_simp

theorem no_rounding (g : Gal(K/ℚ)) (p : Nat.Primes) {Q : ℕ} (h : p.val ^ 2 ∣ Q) :
    low (localFactor g) (precision K Q) p = count Q g p ∧
    high (localFactor g) (precision K Q) p = count Q g p := by
  simp only [low, high, ← count_cast g p h, Nat.floor_natCast, Nat.ceil_natCast, and_self]

theorem exact_loss (S : Finset Nat.Primes) (g : Gal(K/ℚ))
    {p : Nat.Primes} (hp : p ∈ S) {Q : ℕ} (h : p.val ^ 2 ∣ Q) :
    (loss (copies S (count Q g)) p : ℝ) = precision K Q * localFactor g p := by
  rw [copies_rank S _ p hp, count_cast g p h]

theorem exact_bill (S : Finset Nat.Primes) (g : Gal(K/ℚ)) {Q : ℕ}
    (h : ∀ p ∈ S, p.val ^ 2 ∣ Q) :
    bill S (count Q g) = precision K Q * total S (localFactor g) := by
  rw [bill_eq, total, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => by rw [count_cast g p (h p hp), mul_assoc]

theorem exact_height (S : Finset Nat.Primes) (g : Gal(K/ℚ)) {Q : ℕ}
    (h : ∀ p ∈ S, p.val ^ 2 ∣ Q) :
    height (copies S (count Q g)) = precision K Q * total S (localFactor g) := by
  rw [copies_height, exact_bill S g h]

/-- A finite common modulus, irrespective of which directions get tested. -/
def modulus (S : Finset Nat.Primes) : ℕ := ∏ p ∈ S, p.val ^ 2

theorem modulus_pos (S : Finset Nat.Primes) : 0 < modulus S :=
  Finset.prod_pos fun p _ => pow_pos p.property.pos _

theorem modulus_dvd (S : Finset Nat.Primes) (p : Nat.Primes) (hp : p ∈ S) :
    p.val ^ 2 ∣ modulus S :=
  Finset.dvd_prod_of_mem (fun p : Nat.Primes => p.val ^ 2) hp

theorem uniform_exact (L : Type) [Field L] [NumberField L] (S : Finset Nat.Primes) :
    0 < precision L (modulus S) ∧ ∀ g : Gal(L/ℚ),
      let A := copies S (count (modulus S) g)
      A.det ≠ 0 ∧ (∀ p ∈ S, (loss A p : ℝ) = precision L (modulus S) * localFactor g p) ∧
        height A = precision L (modulus S) * total S (localFactor g) := by
  refine ⟨precision_pos L (modulus_pos S), fun g => ?_⟩
  exact ⟨by rw [copies_det]; exact (det_pos _ _).ne',
    fun p hp => exact_loss S g hp (modulus_dvd S p hp), exact_height S g (modulus_dvd S)⟩

end
end FieldTarget.PrimePairs.CylinderDet

#print axioms FieldTarget.PrimePairs.CylinderDet.degreeSum_cast
#print axioms FieldTarget.PrimePairs.CylinderDet.precision_pos
#print axioms FieldTarget.PrimePairs.CylinderDet.count_cast
#print axioms FieldTarget.PrimePairs.CylinderDet.no_rounding
#print axioms FieldTarget.PrimePairs.CylinderDet.exact_loss
#print axioms FieldTarget.PrimePairs.CylinderDet.exact_bill
#print axioms FieldTarget.PrimePairs.CylinderDet.exact_height
#print axioms FieldTarget.PrimePairs.CylinderDet.modulus_pos
#print axioms FieldTarget.PrimePairs.CylinderDet.modulus_dvd
#print axioms FieldTarget.PrimePairs.CylinderDet.uniform_exact
