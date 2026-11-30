import DedekindRelativePrimePrefix
import FactorialTwoCutoffIndex

/-! Use the inclusion of the two factorial gcd lattices for the signed
Dedekind prime weights. The lower field supplies the comparison primes. -/

namespace FieldTarget

open Finset RampPrimeWindow
open scoped Classical

noncomputable section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

def relativeGoodTwoCutoffScore (x : ℝ) : ℝ :=
  ∑ p ∈ range (⌊2 * x⌋₊ + 1), relativeGoodPrimeScore K L p * twoCutoffWeight (x / p)

theorem relativeGoodTwoCutoffScore_eq_mass [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    (x : ℝ) :
    relativeGoodTwoCutoffScore K L x =
      (Module.finrank ℚ L : ℝ) * twoCutoffPrimeMass (relativeGoodNonsplitPrimes K L ⌊2 * x⌋₊) x -
      ((Module.finrank ℚ L : ℝ) - (Module.finrank ℚ K : ℝ)) *
        twoCutoffPrimeMass (relativeGoodSplitPrimes K L ⌊2 * x⌋₊) x := by
  simp only [relativeGoodTwoCutoffScore, twoCutoffPrimeMass, relativeGoodNonsplitPrimes,
    relativeGoodSplitPrimes, filter_filter, sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : relativeGoodPrime K L p
  · rw [relativeGoodPrimeScore, ite_eq_left h,
      relativeDedekindPrimeScore_of_splitTower K L h.1 h.2.1 h.2.2]
    by_cases hK : rationalPrimeSplitsCompletely K p <;>
      by_cases hL : rationalPrimeSplitsCompletely L p <;> simp [h, hK, hL] <;> ring
  · simp [relativeGoodPrimeScore, h]

/-- The signed cutoff using the logarithm of a single positive index. -/
def relativeFactorialTwoCutoffScore (D : ℕ) (x : ℝ) : ℝ :=
  let S := relativeGoodSplitPrimes K L ⌊2 * x⌋₊
  let b : ℕ := ⌊x / 2⌋₊
  (Module.finrank ℚ L : ℝ) * (Real.log (factorialTwoCutoffIndex S D b x) / (2 * (b : ℝ))) -
    ((Module.finrank ℚ L : ℝ) - (Module.finrank ℚ K : ℝ)) * twoCutoffPrimeMass S x

/-- The selector `D` detects splitting upstairs among the comparison
primes. The weighted signed sum then differs from the index by at most
the logarithmic loss from rounding. -/
theorem relativeFactorialTwoCutoffScore_error [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L]
    {x : ℝ} (hx : 2 ≤ x) (D : ℕ)
    (hMask : ∀ p ∈ relativeGoodSplitPrimes K L ⌊2 * x⌋₊,
      p ∣ D ↔ rationalPrimeSplitsCompletely L p) :
    let err := relativeGoodTwoCutoffScore K L x - relativeFactorialTwoCutoffScore K L D x
    0 ≤ err ∧ err ≤ 5 * (Module.finrank ℚ L : ℝ) * Real.log (2 * x) := by
  let S := relativeGoodSplitPrimes K L ⌊2 * x⌋₊
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_filter.mp hp).2.1.1
  have hSupport : S ⊆ range (⌊2 * x⌋₊ + 1) := filter_subset _ _
  have hSet : S.filter (fun p ↦ ¬ p ∣ D) = relativeGoodNonsplitPrimes K L ⌊2 * x⌋₊ := by
    change S.filter (fun p ↦ ¬ p ∣ D) = S.filter (fun p ↦ ¬ rationalPrimeSplitsCompletely L p)
    ext p
    simp only [mem_filter]
    exact and_congr_right (fun hp ↦ not_congr (hMask p hp))
  have h := factorialTwoCutoffIndex_normalized_rounding S hs D hx hSupport
  rw [hSet] at h
  dsimp only at h ⊢
  rw [relativeGoodTwoCutoffScore_eq_mass]
  let d := (Module.finrank ℚ L : ℝ)
  let b : ℕ := ⌊x / 2⌋₊
  let e := twoCutoffPrimeMass (relativeGoodNonsplitPrimes K L ⌊2 * x⌋₊) x -
    Real.log (factorialTwoCutoffIndex S D b x) / (2 * (b : ℝ))
  have he : d * twoCutoffPrimeMass (relativeGoodNonsplitPrimes K L ⌊2 * x⌋₊) x -
      (d - (Module.finrank ℚ K : ℝ)) * twoCutoffPrimeMass S x -
      relativeFactorialTwoCutoffScore K L D x = d * e := by
    dsimp only [relativeFactorialTwoCutoffScore, d, e, S, b]
    ring
  change 0 ≤ _ ∧ _ ≤ _
  rw [he]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) h.1, (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)).trans_eq (by ring)⟩

#print axioms relativeGoodTwoCutoffScore_eq_mass
#print axioms relativeFactorialTwoCutoffScore_error

end
end FieldTarget
