import CompactDirichletFieldLink
import CylinderRankAreaCriterion
import NonCMFieldRelativeArea

namespace FieldTarget
open ArtinPrimitiveRootsConjecture Complex DyadicPrimeWindow Filter Set

theorem sexticRH_of_all_green_areas (P : PrimeHorn.PlaceChoices)
    (area : PrimeHorn.AllRanks.CofinalGreenRankArea P) : DedekindZetaRH Discriminant23GaloisField :=
  PrimeHorn.CylinderAudit.sexticRH_of_rational_dirichlet_and_rank_area P
    (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) area

/-- The comparison with the maximal abelian subfield now takes only its area estimate. -/
theorem allRH_of_twelfth_root_sextic_relative_area
    (area : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
        CofinalPositiveCellArea (relativeNonsplitPrimeCellScore
          (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  allRH_of_dirichlet_and_twelfth_root_sextic_relative_area
    (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) area K

#print axioms compactLFunction_eq_field_off_one
#print axioms publishedDirichletOnFieldPin
#print axioms sexticRH_of_all_green_areas
#print axioms allRH_of_twelfth_root_sextic_relative_area

end FieldTarget
