import SignedPrimePairCount
import DirichletFieldApplications
import LiuStepFive

/-! A surviving positive excursion must register in the ordered reading
of this very cell. This also gives a sufficient criterion on all fields. -/
namespace FieldTarget.PrimePairs
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow LiuStepFive
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

theorem peak_forces_suffix (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (H m : ℕ) (h : 0 < peak (weight K L) H m) (E : ℝ)
    (he : (E * Real.log m)^2 ≤ bandCost (weight K L) H m) :
    ∃ k < m, E < (Module.finrank ℚ K : ℝ) * splitCellSuffixCount K m k -
        (Module.finrank ℚ L : ℝ) * splitCellSuffixCount L m k := by
  obtain ⟨hs,_,hb⟩ := peak_witness (weight K L) H m h
  by_contra! hh
  have hle := relative_cell_le_of_suffix_counts K L m E hh
  rw [← degree_score K L] at hle
  exact hb.not_ge ((pow_le_pow_left₀ hs.le hle 2).trans he)

def ManyPeakCells (a : ℕ → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t,
    Real.exp ((1/2+κ/2)*U) <
      ((peakCells a ⌊Real.exp (κ*U)⌋₊ U ((1+δ)*U)).card:ℝ)

theorem bad_field_many_peaks (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hbad : ¬ DedekindZetaRH L) :
    ManyPeakCells (weight (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L) := by
  let F := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
  let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ L
  have hf : ¬ FewPeakCells (weight F L) := by
    intro h
    exact hbad (dedekindZetaRH_of_dirichlet_and_galois_commutator_prime_area L
      (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin)
      ((relativeDedekindPrimeArea_iff_splitDifference F L).mpr
        ((cofinalRelativeNonsplitArea_iff_splitDifference F L).mp
          ((peak_iff_relative F L).mp (peaks_of_few_cells F L h)))))
  unfold FewPeakCells at hf
  push Not at hf
  obtain ⟨κ,hk,hk',g⟩ := hf
  refine ⟨κ,hk,hk',fun δ hd => ?_⟩
  obtain ⟨t,ht⟩ := g δ hd
  exact ⟨max t 0,fun U hU => ht U ((le_max_left _ _).trans hU) ((le_max_right _ _).trans hU)⟩

theorem all_fields_of_peaks
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      PeakBudget (weight (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  refine allRH_of_twelfth_root_sextic_relative_area ?_ K
  intro L _ _ _ r i
  let F := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
  let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ L
  exact (peak_iff_relative F L).mp (h L r i)

theorem all_fields_of_few_peak_cells
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      FewPeakCells (weight (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  refine all_fields_of_peaks ?_ K
  intro L _ _ _ r i
  exact peaks_of_few_cells _ L (h L r i)

end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.peak_forces_suffix
#print axioms FieldTarget.PrimePairs.all_fields_of_peaks
#print axioms FieldTarget.PrimePairs.all_fields_of_few_peak_cells
#print axioms FieldTarget.PrimePairs.bad_field_many_peaks
