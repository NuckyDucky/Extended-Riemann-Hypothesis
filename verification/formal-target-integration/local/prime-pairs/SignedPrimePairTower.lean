import SignedPrimePairEndgame
import MinimalCompositumFiniteCells

/-! The arithmetic used in the degree-24 scan is tied to the all-field
weight at each prime. A bound on this one tower suffices for the original
sextic by Galois descent. -/

namespace FieldTarget.PrimePairs

open ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn Finset DyadicPrimeWindow
open scoped Classical
noncomputable section

theorem weight_eq_good (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L] {p : ℕ}
    (h : relativeGoodPrime K L p) :
    weight K L p = relativeGoodPrimeScore K L p := by
  rw [relativeGoodPrimeScore, ite_eq_left h,
    relativeDedekindPrimeScore_of_splitTower K L h.1 h.2.1 h.2.2]
  unfold weight degreeMark
  by_cases hk : rationalPrimeSplitsCompletely K p
  · simp [hk]
  · have hl : ¬ rationalPrimeSplitsCompletely L p := fun hL =>
      hk (rationalPrimeSplitsCompletely_of_tower K L h.1 h.2.1 h.2.2 hL)
    simp [hk,hl]

def restrictedMark (P : PlaceChoices) (p : ℕ) : ℝ :=
  if p % 12 = 1 then 8 * signedPrimeCoefficient P p * Real.log p else 0

theorem weight_at_minimal (P : PlaceChoices) {m p : ℕ} (hm : 46 ≤ m) (hp : p ∈ shell m) :
    weight CommutatorField Upper p = restrictedMark P p := by
  have h := mem_filter.mp hp
  rw [weight_eq_good _ _ (relativeGoodPrime_of_mem_cell_of_ge_46 hm h.1 h.2),
    relativeGoodPrimeScore_eq_filtered_signedPrimeCoefficient P]
  simp only [restrictedMark, h.2, true_and]

theorem restricted_distant (P : PlaceChoices) (H : ℕ) {m : ℕ} (hm : 46 ≤ m) :
    distant (weight CommutatorField Upper) H m = distant (restrictedMark P) H m := by
  unfold distant
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  rw [weight_at_minimal P hm hp, weight_at_minimal P hm (mem_filter.mp hq).1]

theorem restricted_far (P : PlaceChoices) (H : ℕ) {U V : ℝ} (hu : Real.log 46 ≤ U) :
    farIntegral (weight CommutatorField Upper) H U V = farIntegral (restrictedMark P) H U V := by
  have h0 : 46 ≤ ⌊Real.exp U⌋₊ := Nat.le_floor (by
    have h := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 46)).mp hu
    exact_mod_cast h)
  unfold farIntegral
  refine sum_congr rfl fun m hm => ?_
  rw [restricted_distant P H (h0.trans (mem_Ico.mp hm).1)]

theorem tower_and_sextic_of_restricted (P : PlaceChoices) (h : FarBudget (restrictedMark P)) :
    DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField := by
  have hf : FarBudget (weight CommutatorField Upper) := by
    intro ε he he'
    obtain ⟨δ,hd,g⟩ := h ε he he'
    refine ⟨δ,hd,fun t => ?_⟩
    obtain ⟨U,hU,hu⟩ := g (max t (Real.log 46))
    refine ⟨U,(le_max_left _ _).trans hU,?_⟩
    rw [restricted_far P _ ((le_max_right _ _).trans hU)]
    exact hu
  have hr := field_of_pairs Upper (far_to_pairs CommutatorField Upper hf)
  let e : Sextic →ₐ[ℚ] Upper := sexticInUpper.val.comp
    (sexticEquiv.trans sexticInUpperEquiv.symm).toAlgHom
  exact ⟨hr,dedekindZetaRH_of_galois_embedding Sextic Upper e hr⟩

theorem class_zero_forces_restricted_pairs (P : PlaceChoices)
    {w : ℂ} (hl : 1/2 < w.re) (hr : w.re ≤ 7/8) (hi : 31 < w.im)
    (hz : discriminant23CharacterFold w = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t,
      Real.exp (ε*U) < farIntegral (restrictedMark P) ⌊Real.exp (ε*U)⌋₊ U ((1+δ)*U) := by
  have hn : ¬ FarBudget (restrictedMark P) :=
    fun h => EighthPass.sexticRH_iff_character_tail.mp
      (tower_and_sextic_of_restricted P h).2 w hl hr hi hz
  unfold FarBudget at hn
  push Not at hn
  exact hn

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.weight_eq_good
#print axioms FieldTarget.PrimePairs.weight_at_minimal
#print axioms FieldTarget.PrimePairs.restricted_distant
#print axioms FieldTarget.PrimePairs.restricted_far
#print axioms FieldTarget.PrimePairs.tower_and_sextic_of_restricted
#print axioms FieldTarget.PrimePairs.class_zero_forces_restricted_pairs
