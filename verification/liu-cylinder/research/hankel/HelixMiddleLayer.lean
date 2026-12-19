import HelixSperner

/-! Assign different subsets of the middle size to the axes. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


theorem place_pair (hd : 2 ≤ d) {u : Fin d → Fin 3} (h : thinPattern u) :
    ∃ i j : Fin d, i ≠ j ∧ (∀ a, u a = 0 → a = i) ∧ (∀ a, u a = 2 → a = j) := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have other (i : Fin d) : ∃ j, j ≠ i := by
    by_cases e : a = i
    · exact ⟨b,e ▸ Ne.symm hab⟩
    · exact ⟨a,e⟩
  by_cases h0 : ∃ i, u i = 0
  · obtain ⟨i,hi⟩ := h0
    have h0' := fun t ht => h 0 (by decide) t i ht hi
    by_cases h2 : ∃ j, u j = 2
    · obtain ⟨j,hj⟩ := h2
      exact ⟨i,j,by grind,h0',fun t ht => h 2 (by decide) t j ht hj⟩
    · obtain ⟨j,hj⟩ := other i
      exact ⟨i,j,Ne.symm hj,h0',fun t ht => (h2 ⟨t,ht⟩).elim⟩
  by_cases h2 : ∃ j, u j = 2
  · obtain ⟨j,hj⟩ := h2
    obtain ⟨i,hi⟩ := other j
    exact ⟨i,j,hi,fun t ht => (h0 ⟨t,ht⟩).elim,fun t ht => h 2 (by decide) t j ht hj⟩
  exact ⟨a,b,hab,fun t ht => (h0 ⟨t,ht⟩).elim,fun t ht => (h2 ⟨t,ht⟩).elim⟩

variable {ι : Type*} [DecidableEq ι]

/-- Use phase 1 exactly at the visits listed for that axis. -/
def binaryPlan (F : Fin d → Finset ι) (l : ι) (i : Fin d) : ℕ :=
  if l ∈ F i then 1 else 0

theorem binary_covers (hd : 2 ≤ d) {F : Fin d → Finset ι} (hw : witnesses F) :
    coversThin (binaryPlan F) := by
  intro u hu
  obtain ⟨i,j,hij,hi,hj⟩ := place_pair hd hu
  obtain ⟨l,h₁,h₂⟩ := hw i j hij
  refine ⟨l,?_⟩
  intro a he
  unfold binaryPlan at he
  split at he
  · rename_i ha
    exact h₂ ((hj a he) ▸ ha)
  · rename_i ha
    exact ha ((hi a he).symm ▸ h₁)

omit [DecidableEq ι] in
/-- Distinct equally sized sets suffice. -/
theorem layer_witnesses {F : Fin d → Finset ι} (hf : Function.Injective F)
    (h : ∀ i, (F i).card = t) : witnesses F := by
  intro i j hij
  by_contra! hn
  have hle : F i ⊆ F j := fun l hl => hn l hl
  exact hij (hf (eq_of_subset_of_card_le hle (by rw [h,h])))

theorem middle_plan (hd : 2 ≤ d) (h : d ≤ m.choose (m/2)) :
    ∃ q : Fin m → Fin d → ℕ, coversThin q ∧ ∀ l i, q l i ≤ 1 := by
  let layer := powersetCard (m/2) (univ : Finset (Fin m))
  have hh : Fintype.card (Fin d) ≤ Fintype.card (↥layer) := by
    simpa [layer,card_powersetCard] using h
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hh
  let F : Fin d → Finset (Fin m) := fun i => (g i).val
  have hw : witnesses F := layer_witnesses (t:=m/2)
    (fun i j h => g.injective (Subtype.ext h)) (fun i => (mem_powersetCard.mp (g i).property).2)
  refine ⟨binaryPlan F,binary_covers hd hw,?_⟩
  intro l i
  unfold binaryPlan
  split <;> decide

#print axioms place_pair
#print axioms binary_covers
#print axioms layer_witnesses
#print axioms middle_plan
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
