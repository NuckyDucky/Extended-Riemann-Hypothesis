import NonCMFieldDescent
import DedekindRelativeNonsplitArea

namespace FieldTarget
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow NumberField Polynomial
open scoped ComplexConjugate
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

theorem allRH_of_dirichlet_and_twelfth_root_sextic_relative_area
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (area : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
        CofinalPositiveCellArea (relativeNonsplitPrimeCellScore
          (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ K
  intro L _ _ _ root inc
  let F := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
  let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ L
  exact dedekindZetaRH_of_dirichlet_and_galois_commutator_prime_area L hD
    ((relativeDedekindPrimeArea_iff_splitDifference F L).mpr
      ((cofinalRelativeNonsplitArea_iff_splitDifference F L).mp (area L root inc)))

end FieldTarget

#print axioms FieldTarget.allRH_of_dirichlet_and_twelfth_root_sextic_relative_area
