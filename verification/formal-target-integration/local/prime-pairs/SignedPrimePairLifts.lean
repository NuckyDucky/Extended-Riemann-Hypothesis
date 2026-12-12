import SignedPrimePairGrounding
import SignedPrimePairProjection
import SignedPrimePairSelection
import SignedPrimePairStrip
import SignedPrimePairSupport
import SignedPrimePairSmallShell
import SignedPrimePairEnergy

/-! A cofinal estimate on the smaller field can be synchronized with an
eventual one-sided estimate on the extra signed contribution. The two
relative widths may differ. No intersection of two cofinal sets is used. -/
namespace FieldTarget.PrimePairs
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset
open scoped Classical
noncomputable section

def blockSet (U δ : ℝ) := (cells U ((1+δ)*U)).image blockIndex

def EventualCorrection (f g : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t,
    ∀ s ⊆ blockSet U δ, selectedGain f s - selectedGain g s ≤ Real.exp (κ*U)

theorem block_set_mono {U d e : ℝ} (hu : 0 ≤ U) (h : d ≤ e) :
    blockSet U d ⊆ blockSet U e := by
  apply image_subset_image
  exact Ico_subset_Ico le_rfl (Nat.ceil_mono (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (add_le_add_right h 1) hu)))

theorem lift_variation_budget (f g : ℕ → ℝ)
    (hg : VariationBudget g) (hc : EventualCorrection f g) : VariationBudget f := by
  rw [budget_iff_same_window_selections] at hg ⊢
  intro κ hk hk'
  obtain ⟨d,hd,good⟩ := hg (κ/2) (by linarith) (by linarith)
  obtain ⟨e,he,b,late⟩ := hc (κ/2) (by linarith) (by linarith)
  refine ⟨min d e,lt_min hd he,fun t => ?_⟩
  obtain ⟨U,hU,hg'⟩ := good (max (max t b) (2/κ))
  have htb := (le_max_left _ _).trans hU
  have hv := (le_max_right _ _).trans hU
  have hu : 0 ≤ U := le_trans (by positivity) hv
  refine ⟨U,(le_max_left _ _).trans htb,fun s hs => ?_⟩
  have h1 := hg' s (Subset.trans hs (block_set_mono hu (min_le_left d e)))
  have h2 := late U ((le_max_right _ _).trans htb) s
    (Subset.trans hs (block_set_mono hu (min_le_right d e)))
  have h3 : 2 ≤ Real.exp (κ/2*U) := by
    linarith only [Real.add_one_le_exp (κ/2*U), (div_le_iff₀ hk).mp hv]
  calc
    _ ≤ 2 * Real.exp (κ/2*U) := by linarith only [h1,h2]
    _ ≤ Real.exp (κ/2*U) * Real.exp (κ/2*U) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp (κ*U) := by rw [← Real.exp_add]; congr 1; ring

abbrev sexticMarks := primeMarks (base Discriminant23GaloisField) Discriminant23GaloisField

theorem supplied_erh_of_sextic_and_corrections
    (hs : VariationBudget sexticMarks)
    (hc : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F],
      (∃ ζ : F, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] F) →
      ¬ IsAbelianGalois ℚ F → PersistentBlockExcess (base F) F →
      ManyPeakCells (weight (base F) F) → ¬ FarBudget (weight (base F) F) →
      EventualCorrection (primeMarks (base F) F) sexticMarks) :
    ExtendedRiemannHypothesis.Statement := by
  apply supplied_erh_iff_remaining_fields.mpr
  intro F _ _ _ root inc hn hb hp hf
  have hv := lift_variation_budget _ _ hs (hc F root inc hn hb hp hf)
  exact ((persistent_block_excess_iff (base F) F).mp hb
    ((square_block_area_iff (base F) F).mp (variation_to_block_area _ _ hv))).elim

theorem failure_forces_correction_excursions
    (hs : VariationBudget sexticMarks) (h : ¬ ExtendedRiemannHypothesis.Statement) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F),
      (∃ ζ : F, IsPrimitiveRoot ζ 12) ∧ Nonempty (Discriminant23GaloisField →ₐ[ℚ] F) ∧
      PersistentBlockExcess (base F) F ∧
      ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > (0:ℝ), ∀ t : ℝ, ∃ U ≥ t,
        ∃ s ⊆ blockSet U δ, Real.exp (κ*U) <
          selectedGain (primeMarks (base F) F) s - selectedGain sexticMarks s := by
  obtain ⟨F,fl,nf,gal,root,inc,_,_,hb,_,_,hv,_⟩ := failure_forces_common_obstruction h
  have hn : ¬ EventualCorrection (primeMarks (base F) F) sexticMarks :=
    fun hc => hv (lift_variation_budget _ _ hs hc)
  unfold EventualCorrection at hn
  push Not at hn
  exact ⟨F,fl,nf,gal,root,inc,hb,hn⟩

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.block_set_mono
#print axioms FieldTarget.PrimePairs.lift_variation_budget
#print axioms FieldTarget.PrimePairs.supplied_erh_of_sextic_and_corrections
#print axioms FieldTarget.PrimePairs.failure_forces_correction_excursions
