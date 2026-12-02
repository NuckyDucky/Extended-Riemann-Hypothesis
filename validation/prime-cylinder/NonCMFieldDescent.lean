import CenteredFieldScope
import DedekindDiscriminant23Integers

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow NumberField Polynomial
open scoped ComplexConjugate
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

private abbrev W := Discriminant23GaloisField

/-- The nonabelian sextic is a subextension of every field in the proving family. -/
theorem not_isAbelianGalois_of_sextic_embedding (N : Type*) [Field N] [NumberField N]
    (ι : W →ₐ[ℚ] N) : ¬ IsAbelianGalois ℚ N := by
  intro h
  let : IsAbelianGalois ℚ N := h
  let : Algebra W N := ι.toAlgebra
  let : IsScalarTower ℚ W N := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact discriminant23_galois_nonabelian (IsAbelianGalois.tower_bot ℚ W N)

/-- The sextic itself precedes the twelfth-root enlargement in this reduction. -/
theorem sextic_has_no_primitive_twelfth_root :
    ¬ ∃ ζ : Discriminant23GaloisField, IsPrimitiveRoot ζ 12 := by
  rintro ⟨ζ, hζ⟩
  have hdiv := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := ℚ) ζ)
  rw [← cyclotomic_eq_minpoly_rat hζ (by decide), natDegree_cyclotomic] at hdiv
  obtain ⟨e⟩ := discriminant23_galois_group
  have hdeg : Module.finrank ℚ W = 6 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ W, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
    decide
  rw [hdeg] at hdiv
  exact (by decide : ¬ Nat.totient 12 ∣ 6) hdiv

/-- The Galois action of the discriminant −23 splitting field has trivial center. -/
private theorem sextic_central_eq_one (a : W ≃ₐ[ℚ] W) (ha : ∀ b, a * b = b * a) : a = 1 := by
  obtain ⟨e⟩ := discriminant23_galois_group
  have center : ∀ s : Equiv.Perm (Fin 3), (∀ t, s * t = t * s) → s = 1 := by decide +kernel
  apply e.injective
  rw [map_one]
  apply center
  intro t
  obtain ⟨b, rfl⟩ := e.surjective t
  simpa only [map_mul] using congrArg e (ha b)

/-- Any rational Galois field containing this sextic is non-CM.
The CM involution would descend to the center of S₃ and fix the sextic pointwise. -/
theorem not_isCMField_of_sextic_embedding (N : Type*) [Field N] [NumberField N]
    [IsGalois ℚ N] (ι : W →ₐ[ℚ] N) : ¬ IsCMField N := by
  classical
  intro hc
  let : IsCMField N := hc
  let : Algebra W N := ι.toAlgebra
  let : IsScalarTower ℚ W N := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let c : N ≃ₐ[ℚ] N := (IsCMField.complexConj N).toRingEquiv.toRatAlgEquiv
  let φ : N →+* ℂ := Classical.choice inferInstance
  have hφ (ψ : N →+* ℂ) (x : N) : ψ (c x) = conj (ψ x) :=
    IsCMField.complexEmbedding_complexConj N ψ x
  have comm (t : N ≃ₐ[ℚ] N) : c * t = t * c := by
    ext x
    apply φ.injective
    exact (hφ φ (t x)).trans (hφ (φ.comp t.toRingHom) x).symm
  let res := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := N) W
  have fixed : res c = 1 := by
    apply sextic_central_eq_one
    intro b
    have onto : Function.Surjective res :=
      AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := W) (E := N)
    obtain ⟨t, rfl⟩ := onto b
    simpa only [map_mul] using congrArg res (comm t)
  let : IsTotallyComplex (discriminant23QuadraticSubfield : Type) :=
    discriminant23_quadratic_totallyComplex
  let : IsTotallyComplex W := isTotallyComplex_of_algebra (discriminant23QuadraticSubfield : Type) W
  apply IsTotallyComplex.complexEmbedding_not_isReal (φ.comp (algebraMap W N))
  ext x
  have hx := AlgEquiv.restrictNormal_commutes c W x
  change algebraMap W N (res c x) = c (algebraMap W N x) at hx
  rw [fixed] at hx
  exact (hφ φ (algebraMap W N x)).symm.trans (congrArg φ hx.symm)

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

/-- The relative version compares the same overfields with their maximal abelian subfields. -/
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

/-- These overfields are non-CM, so this route also works with area on the broader non-CM family. -/
theorem allRH_of_nonCM_twelfth_root_centered_area
    (area : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → ¬ IsCMField L →
        CofinalPositiveCellArea (centeredSplitPrimeCellScore L))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  allRH_of_twelfth_root_sextic_overfield_area
    (fun L _ _ _ root inc ↦ area L root (not_isCMField_of_sextic_embedding L inc)) K

#print axioms not_isAbelianGalois_of_sextic_embedding
#print axioms not_isCMField_of_sextic_embedding
#print axioms sextic_has_no_primitive_twelfth_root
#print axioms allRH_of_twelfth_root_sextic_overfield_RH
#print axioms allRH_of_twelfth_root_sextic_overfield_area
#print axioms allRH_of_dirichlet_and_twelfth_root_sextic_relative_area
#print axioms allRH_of_nonCM_twelfth_root_centered_area

end FieldTarget
