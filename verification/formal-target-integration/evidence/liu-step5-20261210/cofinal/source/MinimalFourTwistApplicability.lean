import MinimalCompositumFiniteCells
import DirichletFieldApplications
import Discriminant23PrimeArea
import Discriminant23NormTwist

namespace FieldTarget.MinimalCompositum

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset PrimeHorn

theorem minimalRH_of_four_twist_area (P : PlaceChoices)
    (h : CofinalPositiveCellArea (fun m ↦
      (2 * ∑ χ : DirichletCharacter ℂ 12, twistedSexticReading P (cellIndices m) χ).re)) :
    DedekindZetaRH Upper := by
  have hCell := (cofinalRelativeNonsplitArea_iff_four_twists P).mpr h
  have hCentered := (cofinalRelativeNonsplitArea_iff_splitDifference CommutatorField Upper).mp hCell
  have hArea := (relativeDedekindPrimeArea_iff_splitDifference CommutatorField Upper).mpr hCentered
  exact dedekindZetaRH_of_dirichlet_and_galois_commutator_prime_area Upper
    (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) hArea

end FieldTarget.MinimalCompositum

#check FieldTarget.discriminant23_isSmallHilbertClassField
#check FieldTarget.discriminant23_relative_residue_degree_eq_class_order
#check FieldTarget.discriminant23_classWeight_not_norm_composed
#check FieldTarget.discriminant23_classFactor_eq_classSeries
#check FieldTarget.discriminant23_classFactor_primeLogDeriv_hasSum
#check FieldTarget.discriminant23_offline_zero_forces_both_prime_areas
#check FieldTarget.discriminant23_classFold_ne_zero_of_cofinal_prime_area
#check FieldTarget.MinimalCompositum.minimalRH_of_four_twist_area
#print axioms FieldTarget.MinimalCompositum.minimalRH_of_four_twist_area
