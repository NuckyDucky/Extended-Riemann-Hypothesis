import HelixSixShape

/-! At least two different entries require a complete turn. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- Count the full turns spread over all visit-axis entries. -/
def wholeTurns (q : Fin m → Fin d → ℕ) :=
  ∑ z : Fin m × Fin d, q z.1 z.2 / 3

variable {ps : List ℕ} {p : Fin 4 → Fin ps.length → ℕ}

/-- Every axis must be used at a row with at least one full turn. -/
theorem need_long_row (hi : independent ps) (hd : ps.length = 6)
    (hp : separates ps 6 p) (i : Fin ps.length) :
    ∃ l j, p l i ≠ 0 ∧ 3 ≤ p l j := by
  obtain ⟨l,h₀,h₄⟩ := required_hits hi hp i
  have hl : p l i ≠ 0 := fun e => h₀ (by simp [axisChoices,e])
  have h : ∃ j, 3 ≤ p l j := by
    by_contra! hn
    have hb (j : Fin ps.length) : p l j ≤ 1 := by
      have h₁ := (six_shape hi hd hp l).1 j
      rwa [Nat.mod_eq_of_lt (hn _)] at h₁
    exact (six_binary_row hi hd hp l hb i).elim h₀ h₄
  obtain ⟨j,hj⟩ := h
  exact ⟨l,j,hl,hj⟩

/-- Any cell can be avoided when finding a long entry. -/
theorem other_long_entry (hi : independent ps) (hd : ps.length = 6)
    (hp : separates ps 6 p) (u : Fin 4) (v : Fin ps.length) :
    ∃ l j, (u,v) ≠ (l,j) ∧ 3 ≤ p l j := by
  let s := switched (fun i => p u i % 3)
  have hs : s.card = 3 := (six_shape hi hd hp u).2
  have hx : ∃ i, i ∉ insert v s := by
    by_contra! hn
    have hc := card_le_card (show univ ⊆ insert v s from fun i _ => hn i)
    rw [card_univ,Fintype.card_fin] at hc
    have ha := card_insert_le v s
    omega
  obtain ⟨i,hi'⟩ := hx
  simp only [mem_insert,not_or] at hi'
  obtain ⟨l,j,hl,hj⟩ := need_long_row hi hd hp i
  by_cases he : u = l
  · subst l
    have hh : p u i % 3 ≠ 1 := fun eq => hi'.2 (mem_filter.mpr ⟨mem_univ i,eq⟩)
    have he₁ := (six_shape hi hd hp u).1 i
    exact ⟨u,i,by simp [Ne.symm hi'.1],by omega⟩
  exact ⟨l,j,by simp [he],hj⟩

/-- Even an arbitrarily large exponent on one entry cannot suffice.
The two required turns occupy distinct cells. -/
theorem two_turns_lower (hi : independent ps) (hd : ps.length = 6)
    (hp : separates ps 6 p) : 2 ≤ wholeTurns p := by
  obtain ⟨u,v,_,hv⟩ := need_long_row hi hd hp ⟨0,by omega⟩
  obtain ⟨l,j,hne,hj⟩ := other_long_entry hi hd hp u v
  let w : Fin 4 × Fin ps.length → ℕ := fun z => p z.1 z.2 / 3
  have h : ∑ z ∈ ({(u,v),(l,j)} : Finset (Fin 4 × Fin ps.length)), w z ≤ wholeTurns p :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair hne] at h
  dsimp only [w] at h
  omega

#print axioms need_long_row
#print axioms other_long_entry
#print axioms two_turns_lower
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
