import DedekindCenteredPrimeArea
import DedekindLiuCMTransfer
import DedekindRelativeNonsplitArea

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow NumberField
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

/-- After the ramified cells, the centered score only counts completely split primes. -/
theorem dedekindRH_of_centered_split_area (L : Type*) [Field L] [NumberField L]
    [IsGalois ℚ L] (area : CofinalPositiveCellArea (centeredSplitPrimeCellScore L)) :
    DedekindZetaRH L :=
  dedekindZetaRH_of_centered_primeArea L
    ((cofinalPositiveCellArea_congr (M := 2 * (NumberField.discr L).natAbs)
      (fun _ hm ↦ centeredDedekindPrimeCellSum_eq_splitPrimeCellScore L hm)).mpr area)

/-- Normal closure and cyclotomic descent restrict the centered arithmetic input to this family. -/
theorem allRH_of_twelfth_root_centered_area
    (area : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → CofinalPositiveCellArea (centeredSplitPrimeCellScore L))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  dedekindZetaRH_of_galois_twelfthRoot_fields
    (fun L _ _ _ root ↦ dedekindRH_of_centered_split_area L (area L root)) K

/-- With the CM conclusion as input, only the non-CM members need the centered bound. -/
theorem allRH_of_cm_and_nonCM_twelfth_root_centered_area
    (cm : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L],
      DedekindContinuationZerosOnLine L)
    (area : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → ¬ IsCMField L →
        CofinalPositiveCellArea (centeredSplitPrimeCellScore L))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  apply dedekindZetaRH_of_galois_twelfthRoot_fields _ K
  intro L _ _ _ root
  by_cases hc : IsCMField L
  · let : IsCMField L := hc
    obtain ⟨Z, hZ, line⟩ := cm L
    apply (dedekindZetaRH_iff_strip hZ).mpr
    intro w hw0 hw1 hz
    exact line w hw0 (fun he ↦ by subst w; norm_num at hw1) hz
  · exact dedekindRH_of_centered_split_area L (area L root hc)

#print axioms dedekindRH_of_centered_split_area
#print axioms allRH_of_twelfth_root_centered_area
#print axioms allRH_of_cm_and_nonCM_twelfth_root_centered_area

/-- In the relative version the reference field is the maximal abelian subfield. -/
theorem allRH_of_dirichlet_cm_and_nonCM_relative_area
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (cm : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L],
      DedekindContinuationZerosOnLine L)
    (area : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → ¬ IsCMField L → ¬ IsAbelianGalois ℚ L →
        CofinalPositiveCellArea (relativeNonsplitPrimeCellScore
          (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  classical
  apply dedekindZetaRH_of_galois_twelfthRoot_fields _ K
  intro L _ _ _ root
  by_cases hc : IsCMField L
  · let : IsCMField L := hc
    obtain ⟨Z, hZ, line⟩ := cm L
    apply (dedekindZetaRH_iff_strip hZ).mpr
    intro w hw0 hw1 hz
    exact line w hw0 (fun he ↦ by subst w; norm_num at hw1) hz
  by_cases hab : IsAbelianGalois ℚ L
  · let : IsAbelianGalois ℚ L := hab
    exact dedekindZetaRH_of_dirichlet_of_abelian hD L
  let F := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
  let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ L
  exact dedekindZetaRH_of_dirichlet_and_galois_commutator_prime_area L hD
    ((relativeDedekindPrimeArea_iff_splitDifference F L).mpr
      ((cofinalRelativeNonsplitArea_iff_splitDifference F L).mp (area L root hc hab)))

#print axioms allRH_of_dirichlet_cm_and_nonCM_relative_area

end FieldTarget
