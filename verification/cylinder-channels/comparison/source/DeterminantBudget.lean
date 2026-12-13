import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Prime.Basic

/-! # The finite prime budget of a nonzero integer

Distinct primes contribute multiplicatively. The exponents record lower
bounds and need not be exact valuations.
-/

namespace FieldTarget.DeterminantBudget

variable (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)

include hp

theorem prod_dvd (e : ℕ → ℕ) {D : ℤ} (hd : ∀ p ∈ S, (p : ℤ) ^ e p ∣ D) :
    (∏ p ∈ S, (p : ℤ) ^ e p) ∣ D := by
  refine Finset.prod_dvd_of_coprime (fun p h q h' hne => ?_) hd
  apply IsCoprime.pow
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
  exact (Nat.coprime_primes (hp p h) (hp q h')).mpr hne

theorem prod_dvd_one {D : ℤ} (hd : ∀ p ∈ S, (p : ℤ) ∣ D) :
    (∏ p ∈ S, (p : ℤ)) ∣ D := by
  simpa using prod_dvd S hp (fun _ => 1) (D := D) (by simpa using hd)

theorem prod_le_abs (e : ℕ → ℕ) {D : ℤ} (hD : D ≠ 0)
    (hd : ∀ p ∈ S, (p : ℤ) ^ e p ∣ D) :
    (∏ p ∈ S, (p : ℤ) ^ e p) ≤ |D| := by
  obtain ⟨k, hk⟩ := prod_dvd S hp e hd
  have hk0 : k ≠ 0 := fun h => hD (by rw [hk, h, mul_zero])
  rw [hk, abs_mul]
  exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hk0))

theorem weighted_log_le (e : ℕ → ℕ) {D : ℤ} (hD : D ≠ 0)
    (hd : ∀ p ∈ S, (p : ℤ) ^ e p ∣ D) :
    ∑ p ∈ S, (e p : ℝ) * Real.log p ≤ Real.log |(D : ℝ)| := by
  have h : (∏ p ∈ S, (p : ℝ) ^ e p) ≤ |(D : ℝ)| := by
    exact_mod_cast prod_le_abs S hp e hD hd
  have hpos : ∀ p ∈ S, 0 < (p : ℝ) ^ e p :=
    fun p hp' => pow_pos (Nat.cast_pos.mpr (hp p hp').pos) _
  have hl := Real.log_le_log (Finset.prod_pos hpos) h
  rw [Real.log_prod (fun p hp' => (hpos p hp').ne')] at hl
  simpa only [Real.log_pow] using hl

end FieldTarget.DeterminantBudget

#print axioms FieldTarget.DeterminantBudget.prod_dvd
#print axioms FieldTarget.DeterminantBudget.prod_dvd_one
#print axioms FieldTarget.DeterminantBudget.prod_le_abs
#print axioms FieldTarget.DeterminantBudget.weighted_log_le
