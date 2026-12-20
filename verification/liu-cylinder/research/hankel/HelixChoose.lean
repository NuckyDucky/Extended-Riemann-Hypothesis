import HelixSample

/-! One offset separates all the functions in a finite family. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



/-- A finite family of distinct functions that agree at most once or along the
whole line on every coordinate line has a common separating sample. -/
theorem choose_sample {α : Type*} {S : Set α} (hS : S.Finite)
    (f : α → (Fin d → ℕ) → ℤ) (hf : Set.InjOn f S)
    (hl : ∀ u ∈ S, ∀ v ∈ S, ∀ x i r s,
      f u (Function.update x i r) = f v (Function.update x i r) →
      f u (Function.update x i s) = f v (Function.update x i s) →
      r = s ∨ f u x = f v x) :
    ∃ z, (∀ i, z i ≤ S.ncard.choose 2) ∧ Set.InjOn (fun u => f u z) S := by
  classical
  let : Fintype S := hS.fintype
  let e : Fin S.ncard ≃ S :=
    (Fintype.equivFinOfCardEq (show Fintype.card S = S.ncard by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])).symm
  let T := ((univ : Finset (Fin S.ncard)) ×ˢ univ).filter (fun p => p.1 < p.2)
  have ht : T.card = S.ncard.choose 2 := by
    simp only [T,card_product_filter_lt,card_univ,Fintype.card_fin]
  let bad (p : Fin S.ncard × Fin S.ncard) (z : Fin d → ℕ) :=
    f (e p.1).val z = f (e p.2).val z
  have witness (p) (hp : p ∈ T) : ∃ z, ¬bad p z := by
    by_contra h
    simp only [not_exists,not_not] at h
    have he : f (e p.1).val = f (e p.2).val := funext h
    have hne := (mem_filter.mp hp).2
    exact hne.ne (e.injective (Subtype.ext (hf (e p.1).property (e p.2).property he)))
  obtain ⟨z,hz,hgood⟩ := dodge_all T bad
    (fun p _ => hl _ (e p.1).property _ (e p.2).property) witness
  rw [ht] at hz
  refine ⟨z,hz,?_⟩
  intro u hu v hv he
  change f u z = f v z at he
  obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨v,hv⟩
  rcases lt_trichotomy i j with h|h|h
  · exact (hgood (i,j) (by simp [T,h]) (by simpa [bad,hi,hj] using he)).elim
  · subst j
    exact congrArg Subtype.val (hi.symm.trans hj)
  · exact (hgood (j,i) (by simp [T,h]) (by simpa [bad,hi,hj] using he.symm)).elim

#print axioms choose_sample
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
