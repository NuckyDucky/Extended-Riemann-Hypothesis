import HelixStripTurns

/-! Literal binary capacity and removal of all whole turns. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

/-- Pascal's identity expresses the gap in capacity as the size of a
row of the full middle layer. -/
theorem middle_gap (hm : 2 ≤ m) :
    m.choose (m/2) = (m-1).choose ((m-1)/2) + (m-1).choose (m/2-1) := by
  have he : (m-1).choose (m/2) = (m-1).choose ((m-1)/2) := by
    by_cases h : m/2 = (m-1)/2
    · rw [h]
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [Nat.choose_eq_choose_pred_add (by omega : 0 < m) (by omega : 0 < m/2),he,add_comm]

/-- Any successful schedule at capacity uses only residues zero and one.
Discarding every whole turn keeps it separating. -/
theorem strip_at_capacity (hi : independent ps) (hm : 5 ≤ m)
    (he : ps.length = m.choose (m/2))
    {q : Fin m → Fin ps.length → ℕ} (h : separates ps 6 q) :
    (∀ l i, q l i % 3 ≤ 1) ∧ separates ps 6 (fun l i => q l i % 3) := by
  have h₁ := middle_density hm
  have h₂ := middle_gap (show 2 ≤ m by omega)
  exact strip_turns hi (by omega) h

/-- Conversely, every antichain works literally in this range. -/
theorem antichain_iff (hi : independent ps)
    (hd : (m-1).choose ((m-1)/2) + 4 ≤ ps.length)
    {F : Fin ps.length → Finset (Fin m)} :
    separates ps 6 (binaryPlan F) ↔ witnesses F := by
  constructor
  · intro h
    have hw := visitSet_witnesses ((must_cover hi (by decide) h).coversThin
      (by decide) (by decide +kernel) (by decide +kernel))
    intro i j hij
    obtain ⟨l,hl,hn⟩ := hw i j hij
    have he := forced_bits hw (by omega)
    have h₁ := he l i
    have h₂ := he l j
    simp only [binaryPlan,hl,hn,↓reduceIte] at h₁ h₂
    exact ⟨l,by by_contra hn';simp [hn'] at h₁,by intro hh;simp [hh] at h₂⟩
  · intro hw
    exact binary_exact hi (by omega) hw fun l => by
      have hx := (row_bounds hw l).2
      omega

#print axioms middle_gap
#print axioms strip_at_capacity
#print axioms antichain_iff
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
