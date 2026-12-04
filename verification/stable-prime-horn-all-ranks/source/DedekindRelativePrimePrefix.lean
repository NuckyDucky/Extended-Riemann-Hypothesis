import DedekindRelativePrimeArea

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Finset NumberField Set
open scoped Classical

noncomputable section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

/-- Primes outside both discriminants. Omitting the other primes changes
every prefix by at most a fixed constant. -/
def relativeGoodPrime (p : ℕ) : Prop :=
  p.Prime ∧ ¬ (p : ℤ) ∣ discr K ∧ ¬ (p : ℤ) ∣ discr L

def relativeGoodPrimeScore (p : ℕ) : ℝ :=
  if relativeGoodPrime K L p then relativeDedekindPrimeScore K L p else 0

/-- The completely split primes of the lower field which are unramified
in both fields, through the integer cutoff `n` inclusive. -/
def relativeGoodSplitPrimes (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun p ↦ relativeGoodPrime K L p ∧ rationalPrimeSplitsCompletely K p)

def relativeGoodNonsplitPrimes (n : ℕ) : Finset ℕ :=
  (relativeGoodSplitPrimes K L n).filter (fun p ↦ ¬ rationalPrimeSplitsCompletely L p)

/-- The exact cumulative nonsplit excess asked for by the two-cutoff proof. -/
theorem relativeGoodPrimePrefix_eq_nonsplit [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (n : ℕ) :
    (∑ p ∈ range (n + 1), relativeGoodPrimeScore K L p) =
      (Module.finrank ℚ L : ℝ) *
        (∑ p ∈ relativeGoodNonsplitPrimes K L n, Real.log p) -
      ((Module.finrank ℚ L : ℝ) - (Module.finrank ℚ K : ℝ)) *
        (∑ p ∈ relativeGoodSplitPrimes K L n, Real.log p) := by
  simp only [relativeGoodNonsplitPrimes, relativeGoodSplitPrimes, filter_filter, sum_filter,
    mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : relativeGoodPrime K L p
  · rw [relativeGoodPrimeScore, ite_eq_left h,
      relativeDedekindPrimeScore_of_splitTower K L h.1 h.2.1 h.2.2]
    by_cases hK : rationalPrimeSplitsCompletely K p <;>
      by_cases hL : rationalPrimeSplitsCompletely L p <;> simp [h, hK, hL] <;> ring
  · simp [relativeGoodPrimeScore, h]

#print axioms relativeGoodPrimePrefix_eq_nonsplit

end
end FieldTarget
