import MinimalCompositumCharacters

namespace FieldTarget.MinimalCompositum

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset PrimeHorn
open scoped Classical
open private completelySplitPrimesInCell from DedekindRelativeNonsplitArea

noncomputable section

private theorem not_dvd_of_discr_support (F : Type) [Field F] [NumberField F]
    {p a b : ℕ} (hp : p.Prime) (h23 : 23 < p)
    (hd : (NumberField.discr F).natAbs = 23 ^ a * 144 ^ b) :
    ¬ (p : ℤ) ∣ NumberField.discr F := by
  intro h
  have h' := Int.natCast_dvd.mp h
  rw [hd] at h'
  rcases hp.dvd_mul.mp h' with h23' | h144
  · exact h23.not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h23'))
  · have h12 : p ∣ 12 := hp.dvd_of_dvd_pow (show p ∣ 12 ^ 2 from hp.dvd_of_dvd_pow h144)
    have hle := Nat.le_of_dvd (by decide : 0 < 12) h12
    omega

/-- Every rational prime in a cell with index at least 46 is good for both fields. -/
theorem relativeGoodPrime_of_mem_cell_of_ge_46 {m p : ℕ} (hm : 46 ≤ m)
    (hc : p ∈ cellIndices m) (hp : p.Prime) :
    relativeGoodPrime CommutatorField Upper p := by
  have hlo : m < 2 * p := (mem_filter.mp hc).2
  have h23 : 23 < p := by omega
  have hd : (NumberField.discr CommutatorField).natAbs = 23 ^ 4 * 144 ^ 2 := by
    rw [NumberField.discr_eq_discr_of_algEquiv CommutatorField commutatorEquiv, lower_discr_abs]
  exact ⟨hp, not_dvd_of_discr_support CommutatorField hp h23 hd,
    not_dvd_of_discr_support Upper hp h23 upper_discr_abs⟩

/-- The historical nonsplit score is the sum of the good-prime scores already from cell 46. -/
theorem relativeNonsplitPrimeCellScore_eq_sum_goodPrime_of_ge_46 {m : ℕ} (hm : 46 ≤ m) :
    relativeNonsplitPrimeCellScore CommutatorField Upper m =
      ∑ p ∈ cellIndices m, relativeGoodPrimeScore CommutatorField Upper p := by
  simp only [relativeNonsplitPrimeCellScore, relativeNonsplitPrimeCellMass,
    completelySplitPrimesInCell, sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hc
  by_cases hp : p.Prime
  · have hgood := relativeGoodPrime_of_mem_cell_of_ge_46 hm hc hp
    rw [relativeGoodPrimeScore, ite_eq_left hgood,
      relativeDedekindPrimeScore_of_splitTower CommutatorField Upper hp hgood.2.1 hgood.2.2]
    by_cases hB : rationalPrimeSplitsCompletely CommutatorField p <;>
      by_cases hL : rationalPrimeSplitsCompletely Upper p <;>
      simp [hp, hB, hL] <;> ring
  · simp [hp, relativeGoodPrimeScore, relativeGoodPrime]

/-- The four original sextic twists give the historical score on every cell from 46 onward. -/
theorem relativeNonsplitPrimeCellScore_eq_four_twists_of_ge_46 (P : PlaceChoices) {m : ℕ}
    (hm : 46 ≤ m) :
    relativeNonsplitPrimeCellScore CommutatorField Upper m =
      (2 * ∑ χ : DirichletCharacter ℂ 12, twistedSexticReading P (cellIndices m) χ).re := by
  rw [relativeNonsplitPrimeCellScore_eq_sum_goodPrime_of_ge_46 hm,
    ← sum_relativeGoodPrimeScore_eq_four_twists, Complex.ofReal_re]

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.relativeGoodPrime_of_mem_cell_of_ge_46
#print axioms FieldTarget.MinimalCompositum.relativeNonsplitPrimeCellScore_eq_sum_goodPrime_of_ge_46
#print axioms FieldTarget.MinimalCompositum.relativeNonsplitPrimeCellScore_eq_four_twists_of_ge_46
