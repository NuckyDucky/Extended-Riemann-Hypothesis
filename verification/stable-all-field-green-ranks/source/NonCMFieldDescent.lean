import CenteredFieldScope
import DedekindTwelfthRootTarget
import DedekindDiscriminant23Integers

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow NumberField Polynomial

private abbrev W := Discriminant23GaloisField

/-- Adjoin the roots of the fixed cubic and take a rational normal closure. -/
theorem allRH_of_twelfth_root_sextic_overfield_RH
    (upper : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) → DedekindZetaRH L)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  classical
  apply dedekindZetaRH_of_galois_twelfthRoot_fields _ K
  intro F _ _ _ root
  let f := discriminant23Cubic.map (algebraMap ℚ F)
  let E := f.SplittingField
  let : NumberField E := { to_charZero := inferInstance,
                           to_finiteDimensional := Module.Finite.trans F E }
  let N := RationalNormalClosure E
  let en : E →ₐ[ℚ] N := IsScalarTower.toAlgHom ℚ E N
  let fe : F →ₐ[ℚ] E := IsScalarTower.toAlgHom ℚ F E
  have split : (discriminant23Cubic.map (algebraMap ℚ E)).Splits := by
    have hs := Polynomial.SplittingField.splits f
    change ((discriminant23Cubic.map (algebraMap ℚ F)).map (algebraMap F E)).Splits at hs
    rw [Polynomial.map_map] at hs
    rw [Subsingleton.elim ((algebraMap F E).comp (algebraMap ℚ F)) (algebraMap ℚ E)] at hs
    exact hs
  let embed : W →ₐ[ℚ] N := en.comp (Polynomial.SplittingField.lift discriminant23Cubic split)
  obtain ⟨ζ, hζ⟩ := root
  let fn := en.comp fe
  exact dedekindZetaRH_of_galois_embedding F N fn (upper N ⟨fn ζ, hζ.map_of_injective fn.injective⟩ embed)

/-- The centered estimate on overfields of this one sextic and the twelfth roots suffices. -/
theorem allRH_of_twelfth_root_sextic_overfield_area
    (area : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
        CofinalPositiveCellArea (centeredSplitPrimeCellScore L))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  allRH_of_twelfth_root_sextic_overfield_RH
    (fun L _ _ _ root inc ↦ dedekindRH_of_centered_split_area L (area L root inc)) K

#print axioms allRH_of_twelfth_root_sextic_overfield_RH
#print axioms allRH_of_twelfth_root_sextic_overfield_area

end FieldTarget
