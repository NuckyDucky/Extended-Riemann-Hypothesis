import DedekindCenteredPrimeArea

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow NumberField

/-- After the ramified cells, the centered score only counts completely split primes. -/
theorem dedekindRH_of_centered_split_area (L : Type*) [Field L] [NumberField L]
    [IsGalois ℚ L] (area : CofinalPositiveCellArea (centeredSplitPrimeCellScore L)) :
    DedekindZetaRH L :=
  dedekindZetaRH_of_centered_primeArea L
    ((cofinalPositiveCellArea_congr (M := 2 * (NumberField.discr L).natAbs)
      (fun _ hm ↦ centeredDedekindPrimeCellSum_eq_splitPrimeCellScore L hm)).mpr area)

#print axioms dedekindRH_of_centered_split_area

end FieldTarget
