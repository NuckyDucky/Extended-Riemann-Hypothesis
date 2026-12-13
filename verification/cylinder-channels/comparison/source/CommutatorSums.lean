import SignedPrimePairGrounding

namespace FieldTarget.PrimePairs
open scoped Classical

variable {K : Type} [Field K] [NumberField K] [Fintype Gal(K/ℚ)]

theorem residue_full_field (r : Gal(K/ℚ) → ℂ) :
    (∑ g, if ∀ x : K, g x = x then r g else 0) = r 1 := by
  rw [Finset.sum_eq_single (1 : Gal(K/ℚ))]
  · simp
  · intro g _ hg
    exact ite_eq_right fun h => hg (AlgEquiv.ext h)
  · simp

theorem residue_abelian_base (r : Gal(K/ℚ) → ℂ) [Fintype (commutator Gal(K/ℚ))] :
    (∑ g, if ∀ x : base K, g (x : K) = (x : K) then r g else 0) =
      ∑ g : commutator Gal(K/ℚ), r g := by
  let H := commutator Gal(K/ℚ)
  have hmem (g : Gal(K/ℚ)) : (∀ x : base K, g (x : K) = (x : K)) ↔ g ∈ H := by
    conv_rhs => rw [← IntermediateField.fixingSubgroup_fixedField H,
      IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x x.property⟩
  simp_rw [hmem]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (p := fun g => g ∈ H) _ (by simp) r

#print axioms FieldTarget.PrimePairs.residue_full_field
#print axioms FieldTarget.PrimePairs.residue_abelian_base
end FieldTarget.PrimePairs

