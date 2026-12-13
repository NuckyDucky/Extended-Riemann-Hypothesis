import PowerRadical
import SignedPrimePairTower

namespace FieldTarget.PowerRadical
open Finset PrimeHorn MinimalCompositum PrimePairs OAI.NumberTheory.ABC
open scoped Classical
noncomputable section

/-- In the residue-one cylinder, turn primes split in the commutator
field and do not split completely in the degree-24 field. -/
def turnPrimes (m : ℕ) : Finset ℕ :=
  (shell m).filter fun p => p % 12 = 1 ∧ rationalPrimeSplitsCompletely CommutatorField p ∧
    ¬ rationalPrimeSplitsCompletely Upper p

def splitPrimes (m : ℕ) : Finset ℕ :=
  (shell m).filter fun p => p % 12 = 1 ∧ rationalPrimeSplitsCompletely Upper p

def turnProduct (m : ℕ) := ∏ p ∈ turnPrimes m, p
def splitProduct (m : ℕ) := ∏ p ∈ splitPrimes m, p

theorem cylinder_products (m : ℕ) :
    0 < turnProduct m ∧ 0 < splitProduct m ∧ (turnProduct m).Coprime (splitProduct m) := by
  apply disjoint_products (S := turnPrimes m) (T := splitPrimes m)
  · exact fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2
  · exact fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2
  · exact disjoint_left.mpr fun _ ht hs => (mem_filter.mp ht).2.2.2 (mem_filter.mp hs).2.2

theorem cylinder_mark (P : PlaceChoices) {p : ℕ} (hp : p.Prime) :
    restrictedMark P p / 8 =
      (if p % 12 = 1 ∧ rationalPrimeSplitsCompletely CommutatorField p ∧
        ¬ rationalPrimeSplitsCompletely Upper p then Real.log p else 0) -
      2 * (if p % 12 = 1 ∧ rationalPrimeSplitsCompletely Upper p then Real.log p else 0) := by
  by_cases hm : p % 12 = 1
  · have hc : ¬ (p : ℤ) ∣ NumberField.discr CommutatorField := by
      rw [NumberField.discr_eq_discr_of_algEquiv CommutatorField commutatorEquiv]
      exact good_lower hp hm
    have hu := good_upper hp hm
    have hd : Module.finrank ℚ CommutatorField = 8 :=
      commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
    rw [restrictedMark, ite_eq_left hm, ← relativeGoodPrimeScore_eq_eight_signedPrimeCoefficient P hp hm,
      ← weight_eq_good CommutatorField Upper ⟨hp,hc,hu⟩, weight, degreeMark, degreeMark, hd,
      upper_finrank]
    by_cases h : rationalPrimeSplitsCompletely Upper p
    · have hl := rationalPrimeSplitsCompletely_of_tower CommutatorField Upper hp hc hu h
      norm_num [h,hl,hm]
      ring
    · by_cases hl : rationalPrimeSplitsCompletely CommutatorField p <;>
        norm_num [h,hl,hm]
  · simp [restrictedMark, hm]

theorem score_log_ratio (P : PlaceChoices) (m : ℕ) :
    score (restrictedMark P) m / 8 =
      Real.log ((turnProduct m : ℝ) / (splitProduct m : ℝ)^2) := by
  obtain ⟨ha,hb,_⟩ := cylinder_products m
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, turnProduct, splitProduct,
    Nat.cast_prod, Nat.cast_prod, Real.log_prod, Real.log_prod]
  · rw [turnPrimes, splitPrimes, sum_filter, sum_filter, score, sum_div, mul_sum,
      ← sum_sub_distrib, Nat.cast_ofNat]
    exact sum_congr rfl fun p hp => cylinder_mark P (mem_filter.mp hp).2
  · exact fun _ hp => Nat.cast_ne_zero.mpr (mem_filter.mp (mem_filter.mp hp).1).2.ne_zero
  · exact fun _ hp => Nat.cast_ne_zero.mpr (mem_filter.mp (mem_filter.mp hp).1).2.ne_zero

theorem cylinder_bound (habc : Conjecture) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ m k : ℕ, 0 < k → turnProduct m ≠ (splitProduct m)^2 →
      ((max (turnProduct m) ((splitProduct m)^2) : ℕ) : ℝ)^k ≤
        K * ((turnProduct m:ℝ)*splitProduct m*
          radical (difference (turnProduct m) (splitProduct m) k))^(1+ε) := by
  obtain ⟨K,hK,h⟩ := powered_bound habc ε hε
  refine ⟨K,hK,fun m k => ?_⟩
  obtain ⟨ha,hb,hc⟩ := cylinder_products m
  exact h _ _ k ha hb hc

end
end FieldTarget.PowerRadical
#print axioms FieldTarget.PowerRadical.cylinder_products
#print axioms FieldTarget.PowerRadical.cylinder_mark
#print axioms FieldTarget.PowerRadical.score_log_ratio
#print axioms FieldTarget.PowerRadical.cylinder_bound
