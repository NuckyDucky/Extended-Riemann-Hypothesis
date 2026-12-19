import HelixUnturned

/-! The cost of keeping one visit constant. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {F : Fin d → Finset (Fin m)}

private theorem axis_bound {α : Type} [Fintype α] {n : ℕ}
    {G : Fin n → Finset α} (h : witnesses G) :
    n ≤ (Fintype.card α).choose (Fintype.card α / 2) := by
  classical
  have bound := h.antichain.sperner
  rwa [card_image_of_injective _ h.injective,card_univ,Fintype.card_fin] at bound

/-- If a row is constant on some axes, their labels still form an
antichain after dropping the row. -/
theorem constant_row_bound (hw : witnesses F) (l : Fin m) (s : Finset (Fin d))
    (h : ∀ i ∈ s, ∀ j ∈ s, l ∈ F i → l ∈ F j) :
    s.card ≤ (m-1).choose ((m-1)/2) := by
  let T := (univ : Finset (Fin m)).erase l
  let e := (Finset.equivFin s).symm
  let G : Fin s.card → Finset (↥T) := fun i => univ.filter fun t => t.val ∈ F (e i)
  have hg : witnesses G := by
    intro i j hij
    obtain ⟨u,hi,hj⟩ := hw (e i) (e j) fun he => hij (e.injective (Subtype.ext he))
    have hn : u ≠ l := by
      rintro rfl
      exact hj (h _ (e i).property _ (e j).property hi)
    exact ⟨⟨u,mem_erase.mpr ⟨hn,mem_univ _⟩⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,
      fun hh => hj (mem_filter.mp hh).2⟩
  have bound := axis_bound hg
  have ht : Fintype.card (↥T) = m-1 := by
    rw [Fintype.card_coe,show T = univ.erase l from rfl,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rwa [ht] at bound

/-- Every row has substantial support on both sides near capacity. -/
theorem row_bounds (hw : witnesses F) (l : Fin m) :
    (switched (binaryPlan F l)).card ≤ (m-1).choose ((m-1)/2) ∧
      d ≤ (switched (binaryPlan F l)).card + (m-1).choose ((m-1)/2) := by
  let s := switched (binaryPlan F l)
  have h₁ : s.card ≤ (m-1).choose ((m-1)/2) :=
    constant_row_bound hw l s fun _ _ j hj _ => (switched_binary F j l).mp hj
  have h₂ : sᶜ.card ≤ (m-1).choose ((m-1)/2) :=
    constant_row_bound hw l sᶜ fun i hi _ _ he =>
      (mem_compl.mp hi ((switched_binary F i l).mpr he)).elim
  rw [Finset.card_compl,Fintype.card_fin] at h₂
  exact ⟨h₁,show d ≤ s.card + _ by omega⟩

#print axioms constant_row_bound
#print axioms row_bounds
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
