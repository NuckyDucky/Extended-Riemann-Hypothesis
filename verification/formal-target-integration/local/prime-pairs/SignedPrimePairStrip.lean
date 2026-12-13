import SignedPrimePairTower

/-! Standalone strip consequence and stronger obstruction without a height cutoff.
Compiled after the shared declarations in the hosted replay. -/
namespace FieldTarget.PrimePairs
open ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn

theorem all_fields_of_distant_pairs
    (h : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
      (∃ ζ : F, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] F) →
      FarBudget (weight (base F) F)) (K : Type) [Field K] [NumberField K] :
    DedekindZetaRH K := by
  refine allRH_of_twelfth_root_sextic_overfield_RH ?_ K
  intro F _ _ _ r i
  exact field_of_pairs F (far_to_pairs (base F) F (h F r i))

theorem class_zero_forces_restricted_pairs_in_strip (P : PlaceChoices)
    {w : ℂ} (hl : 1/2 < w.re) (hr : w.re < 1)
    (hz : discriminant23CharacterFold w = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t,
      Real.exp (ε*U) < farIntegral (restrictedMark P) ⌊Real.exp (ε*U)⌋₊ U ((1+δ)*U) := by
  have hn : ¬ FarBudget (restrictedMark P) := by
    intro h
    have h0 : 0 < w.re := by linarith
    have hh := (dedekindZetaRH_iff_strip
      (mixedThetaContinuation_isDedekind Discriminant23GaloisField)).mp
      (tower_and_sextic_of_restricted P h).2
    exact hl.ne' (hh w h0 hr
      ((discriminant23_dedekind_zero_iff_base_or_character w h0 hr).mpr (.inr hz)))
  unfold FarBudget at hn
  push Not at hn
  exact hn

end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.all_fields_of_distant_pairs
#print axioms FieldTarget.PrimePairs.class_zero_forces_restricted_pairs_in_strip
