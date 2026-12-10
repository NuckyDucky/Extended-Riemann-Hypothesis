import MinimalCompositumScore
import Step5CharacterFilter
import DedekindRelativeNonsplitArea

namespace FieldTarget.MinimalCompositum

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset PrimeHorn

noncomputable section

/-- The original signed sextic reading twisted by one rational character, on the primes of s. -/
def twistedSexticReading (P : PlaceChoices) (s : Finset ℕ) (χ : DirichletCharacter ℂ 12) : ℂ :=
  ∑ p ∈ s.filter Nat.Prime, χ (p : ZMod 12) * ((signedPrimeCoefficient P p * Real.log p : ℝ) : ℂ)

/-- The actual commutator tower score on any finite set is twice the four twisted readings. -/
theorem sum_relativeGoodPrimeScore_eq_four_twists (P : PlaceChoices) (s : Finset ℕ) :
    ((∑ p ∈ s, relativeGoodPrimeScore CommutatorField Upper p : ℝ) : ℂ) =
      2 * ∑ χ : DirichletCharacter ℂ 12, twistedSexticReading P s χ := by
  classical
  have hf : (s.filter Nat.Prime).filter (fun p ↦ p % 12 = 1) =
      s.filter (fun p ↦ p.Prime ∧ p % 12 = 1) := by
    ext p
    simp only [mem_filter, and_assoc]
  unfold twistedSexticReading
  rw [← LiuStepFive.mod_twelve_weight_sum (s.filter Nat.Prime)
    (fun p ↦ ((signedPrimeCoefficient P p * Real.log p : ℝ) : ℂ)), hf,
    sum_relativeGoodPrimeScore_eq_eight_filtered]
  push_cast
  ring

/-- The historically defined nonsplit cell of the minimal tower has this same signed reading. -/
theorem relativeNonsplitPrimeCellScore_eq_four_twists (P : PlaceChoices) {m : ℕ}
    (hB : 2 * (NumberField.discr CommutatorField).natAbs ≤ m)
    (hL : 2 * (NumberField.discr Upper).natAbs ≤ m) :
    relativeNonsplitPrimeCellScore CommutatorField Upper m =
      (2 * ∑ χ : DirichletCharacter ℂ 12, twistedSexticReading P (cellIndices m) χ).re := by
  rw [← sum_relativeGoodPrimeScore_eq_four_twists, Complex.ofReal_re,
    relativeNonsplitPrimeCellScore_eq_splitDifference CommutatorField Upper hB hL,
    ← relativeDedekindPrimeCellSum_eq_splitDifference CommutatorField Upper hB hL]
  apply sum_congr rfl
  intro p hp
  have hlo : m < 2*p := (mem_filter.mp hp).2
  have unram (F : Type) [Field F] [NumberField F] (hd : 2 * (NumberField.discr F).natAbs ≤ m) :
      ¬ (p : ℤ) ∣ NumberField.discr F := by
    intro h
    have hp_le := Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
      (Int.natCast_dvd.mp h)
    omega
  by_cases hpr : p.Prime
  · simp [relativeGoodPrimeScore, relativeGoodPrime, hpr, unram CommutatorField hB, unram Upper hL]
  · simp [relativeGoodPrimeScore, relativeGoodPrime, relativeDedekindPrimeScore, hpr,
      dedekindPrimeScore_nonprime CommutatorField hpr, dedekindPrimeScore_nonprime Upper hpr]

/-- The exact cofinal one-sided area in Step 5 for this tower, expressed in the four readings. -/
theorem cofinalRelativeNonsplitArea_iff_four_twists (P : PlaceChoices) :
    CofinalPositiveCellArea (relativeNonsplitPrimeCellScore CommutatorField Upper) ↔
    CofinalPositiveCellArea (fun m ↦
      (2 * ∑ χ : DirichletCharacter ℂ 12, twistedSexticReading P (cellIndices m) χ).re) := by
  apply cofinalPositiveCellArea_congr
    (M := max (2 * (NumberField.discr CommutatorField).natAbs) (2 * (NumberField.discr Upper).natAbs))
  intro m hm
  exact relativeNonsplitPrimeCellScore_eq_four_twists P ((le_max_left _ _).trans hm)
    ((le_max_right _ _).trans hm)

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.sum_relativeGoodPrimeScore_eq_four_twists
#print axioms FieldTarget.MinimalCompositum.relativeNonsplitPrimeCellScore_eq_four_twists
#print axioms FieldTarget.MinimalCompositum.cofinalRelativeNonsplitArea_iff_four_twists
