import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace SuperZeta.OddScale

open Set

/-- Retain any set of independent coordinates and multiply each other
coordinate by a nonzero rational function of the retained coordinates.
This works for arbitrary families, with no bound on the powers used. -/
theorem rescale {ι F E : Type*} [Field F] [Field E] [Algebra F E]
    (x c : ι → E) (s : Set ι) (hx : AlgebraicIndependent F x)
    (hfix : ∀ i ∈ s, c i = 1)
    (hc : ∀ i, c i ∈ IntermediateField.adjoin F (x '' s))
    (hn : ∀ i, c i ≠ 0) :
    AlgebraicIndependent F (fun i => c i * x i) := by
  let y : ι → E := fun i => c i * x i
  change AlgebraicIndependent F y
  refine algebraicIndependent_of_set_of_finite s ?_ ?_
  · have heq : (fun i : s => y i) = fun i : s => x i := by
      funext i
      simp only [y,hfix i i.prop,one_mul]
    rw [heq]
    exact hx.comp (fun i : s => i.val) Subtype.val_injective
  intro t _ _ i his hit
  let K := IntermediateField.adjoin F (x '' (s ∪ t))
  have hk : IntermediateField.adjoin F (x '' s) ≤ K :=
    IntermediateField.adjoin.mono _ _ _ (Set.image_mono Set.subset_union_left)
  have hm (j : ι) : c j ∈ K := hk (hc j)
  have hsub : Algebra.adjoin F (y '' t) ≤ K.toSubalgebra := by
    apply Algebra.adjoin_le
    rintro w ⟨j,hj,rfl⟩
    exact K.mul_mem (hm j) (IntermediateField.subset_adjoin _ _ ⟨j,Or.inr hj,rfl⟩)
  have ht : Transcendental K (x i) := by
    exact IntermediateField.transcendental_adjoin_iff.mpr
      (hx.transcendental_adjoin (s := s ∪ t) (i := i) (by simp [his,hit]))
  refine Transcendental.of_tower_top_of_subalgebra_le hsub ?_
  change Transcendental K (c i * x i)
  intro halg
  have hi : IsAlgebraic K ((c i)⁻¹) :=
    isAlgebraic_algebraMap (⟨(c i)⁻¹, K.inv_mem (hm i)⟩ : K)
  apply ht
  simpa only [← mul_assoc,inv_mul_cancel₀ (hn i),one_mul] using hi.mul halg

end SuperZeta.OddScale
#print axioms SuperZeta.OddScale.rescale
