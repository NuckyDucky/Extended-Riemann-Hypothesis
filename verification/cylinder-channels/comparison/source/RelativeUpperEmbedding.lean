import MinimalCompositumScore

/-! # Embedding the degree-24 compositum

The coprime discriminant argument for the internal sextic and cyclotomic
subfields gives an isomorphism from their tensor product to the upper
field. Thus the two specified embeddings can be used simultaneously,
even without a normality hypothesis on the receiving field.
-/

namespace FieldTarget.MinimalCompositum

open IntermediateField
open scoped TensorProduct

noncomputable section

private def upperTensor :
    ↥sexticInUpper ⊗[ℚ] ↥cyclotomicInUpper ≃ₐ[ℚ] Upper := by
  have h := IntermediateField.linearDisjoint_iff'.mp upper_linearDisjoint
  have ht : sexticInUpper.toSubalgebra ⊔ cyclotomicInUpper.toSubalgebra = ⊤ := by
    rw [← sup_toSubalgebra_of_left, upper_sup]
    rfl
  exact h.mulMap.trans ((Subalgebra.equivOfEq _ _ ht).trans Subalgebra.topEquiv)

private theorem upperTensor_apply (x : sexticInUpper) (y : cyclotomicInUpper) :
    upperTensor (x ⊗ₜ[ℚ] y) = (x : Upper) * (y : Upper) := rfl

variable (L : Type) [Field L] [NumberField L]

/-- Combine two supplied embeddings with their actual choices on the factors. -/
def upperOfFactors (i : Sextic →ₐ[ℚ] L) (j : ↥cyclotomic →ₐ[ℚ] L) :
    Upper →ₐ[ℚ] L :=
  (Algebra.TensorProduct.productMap
    (i.comp (sexticInUpperEquiv.trans sexticEquiv.symm).toAlgHom)
    (j.comp cyclotomicInUpperEquiv.toAlgHom)).comp upperTensor.symm.toAlgHom

theorem upperOfFactors_apply (i : Sextic →ₐ[ℚ] L) (j : ↥cyclotomic →ₐ[ℚ] L)
    (x : sexticInUpper) (y : cyclotomicInUpper) :
    upperOfFactors L i j ((x : Upper) * (y : Upper)) =
      i (sexticEquiv.symm (sexticInUpperEquiv x)) * j (cyclotomicInUpperEquiv y) := by
  rw [← upperTensor_apply, upperOfFactors, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  rfl

private def rootEmbedding {ζ : L} (hζ : IsPrimitiveRoot ζ 12) : ↥cyclotomic →ₐ[ℚ] L :=
  ((IsCyclotomicExtension.zeta_spec 12 ℚ ↥cyclotomic).embeddingsEquivPrimitiveRoots L
    (Polynomial.cyclotomic.irreducible_rat (by decide))).symm
      ⟨ζ, (mem_primitiveRoots (by decide : 0 < 12)).mpr hζ⟩

/-- The map used by the twelfth-root and sextic overfield reduction. -/
def upperEmbedding (root : ∃ ζ : L, IsPrimitiveRoot ζ 12) (i : Sextic →ₐ[ℚ] L) :
    Upper →ₐ[ℚ] L :=
  upperOfFactors L i (rootEmbedding L root.choose_spec)

theorem upperEmbedding_sextic (root : ∃ ζ : L, IsPrimitiveRoot ζ 12)
    (i : Sextic →ₐ[ℚ] L) (x : Sextic) : upperEmbedding L root i (sexticAlgHom x) = i x := by
  have h := upperOfFactors_apply L i (rootEmbedding L root.choose_spec)
    (sexticInUpperEquiv.symm (sexticEquiv x)) 1
  rw [map_one, map_one, mul_one, AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply] at h
  rw [OneMemClass.coe_one, mul_one] at h
  exact h

theorem upperEmbedding_root (root : ∃ ζ : L, IsPrimitiveRoot ζ 12)
    (i : Sextic →ₐ[ℚ] L) : upperEmbedding L root i
      (inclusion (le_sup_right : cyclotomic ≤ upperField)
        (IsCyclotomicExtension.zeta 12 ℚ ↥cyclotomic)) = root.choose := by
  let z := IsCyclotomicExtension.zeta 12 ℚ ↥cyclotomic
  have h := upperOfFactors_apply L i (rootEmbedding L root.choose_spec)
    1 (cyclotomicInUpperEquiv.symm z)
  rw [map_one, map_one, map_one, one_mul, AlgEquiv.apply_symm_apply,
    OneMemClass.coe_one, one_mul] at h
  have he : rootEmbedding L root.choose_spec z = root.choose := by
    let e := (IsCyclotomicExtension.zeta_spec 12 ℚ ↥cyclotomic).embeddingsEquivPrimitiveRoots L
      (Polynomial.cyclotomic.irreducible_rat (by decide))
    exact congrArg Subtype.val (e.apply_symm_apply
      ⟨root.choose, (mem_primitiveRoots (by decide : 0 < 12)).mpr root.choose_spec⟩)
  exact h.trans he

theorem upperEmbedding_nonempty (root : ∃ ζ : L, IsPrimitiveRoot ζ 12)
    (i : Sextic →ₐ[ℚ] L) : Nonempty (Upper →ₐ[ℚ] L) :=
  ⟨upperEmbedding L root i⟩

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.upperOfFactors_apply
#print axioms FieldTarget.MinimalCompositum.upperEmbedding_sextic
#print axioms FieldTarget.MinimalCompositum.upperEmbedding_root
#print axioms FieldTarget.MinimalCompositum.upperEmbedding_nonempty
