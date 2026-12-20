import HelixBinaryExact

/-! Counting the switches at a visit. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- A row indexed by l hits at least as many axes as there are ways to
choose the other r-1 visits. No assumption on the order of the labels. -/
theorem full_row {F : Fin d → Finset (Fin m)} {r : ℕ} (hr : 0 < r)
    (hf : Set.range F = ↑(powersetCard r (univ : Finset (Fin m)))) (l : Fin m) :
    (m-1).choose (r-1) ≤ (switched (binaryPlan F l)).card := by
  let A := powersetCard (r-1) ((univ : Finset (Fin m)).erase l)
  let row := switched (binaryPlan F l)
  have hm (s : Finset (Fin m)) (hs : s ∈ A) : l ∉ s := fun h =>
    notMem_erase _ _ ((mem_powersetCard.mp hs).1 h)
  have inj : Set.InjOn (fun s => insert l s) (↑A : Set (Finset (Fin m))) := by
    intro a ha b hb e
    have eq := congrArg (fun s : Finset (Fin m) => s.erase l) e
    simpa only [erase_insert (hm _ ha),erase_insert (hm _ hb)] using eq
  have sub : A.image (fun s => insert l s) ⊆ row.image F := by
    intro u hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    have he : insert l s ∈ Set.range F := by
      rw [hf]
      apply mem_powersetCard.mpr
      refine ⟨subset_univ _,?_⟩
      rw [card_insert_of_notMem (hm s hs),(mem_powersetCard.mp hs).2]
      omega
    obtain ⟨i,hi⟩ := he
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,hi⟩
    simp [binaryPlan,hi]
  have hh := (card_le_card sub).trans card_image_le
  rw [card_image_of_injOn inj] at hh
  simpa only [A,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] using hh

#print axioms full_row
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
