import SignedPrimePairPeaks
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

end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.peak_forces_suffix
#print axioms FieldTarget.PrimePairs.all_fields_of_peaks
