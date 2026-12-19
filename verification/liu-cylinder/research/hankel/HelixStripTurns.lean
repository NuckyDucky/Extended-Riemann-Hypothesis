import HelixRowBounds

/-! Why whole turns are dispensable near capacity. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ} {q : Fin m → Fin d → ℕ}

/-- An axis whose exponent has residue 2 rules out the simultaneous
requests made by most other axes. This costs capacity. -/
theorem unmarked_visits (hw : witnesses (visitSet q))
    (hd : (m-1).choose ((m-1)/2) + 2 ≤ d) (l : Fin m) :
    markOne (q l) = none := by
  cases hl : markOne (q l) with
  | none => rfl
  | some i =>
    have sub : switched (binaryPlan (visitSet q) l) ⊆ {i} := by
      intro j hj
      rw [switched_binary,visitSet] at hj
      rw [mem_singleton]
      split at hj
      · have hh := (mem_filter.mp hj).2
        rw [hl] at hh
        exact (Option.some.inj hh).symm
      · have hh := (mem_filter.mp hj).2.1
        rw [hl] at hh
        contradiction
    have hc := card_le_card sub
    rw [card_singleton] at hc
    have h := (row_bounds hw l).2
    omega

/-- Strip whole turns by reducing each exponent modulo three. -/
theorem forced_bits (hw : witnesses (visitSet q))
    (hd : (m-1).choose ((m-1)/2) + 2 ≤ d) (l : Fin m) (i : Fin d) :
    q l i % 3 = binaryPlan (visitSet q) l i := by
  have hl := unmarked_visits hw hd
  have he : l ∈ visitSet q i ↔ missed (q l i) = 2 := by simp [visitSet,hl]
  have h := markOne_none (hl l) i
  simp only [binaryPlan,he]
  have hr : missed (q l i) = missed (q l i % 3) := by
    apply Fin.ext
    simp [missed]
  rw [hr] at h ⊢
  have ht : q l i % 3 = 0 ∨ q l i % 3 = 1 ∨ q l i % 3 = 2 := by omega
  rcases ht with ht|ht|ht <;> rw [ht] at h ⊢
  · decide
  · decide
  · exact (h (by decide)).elim

/-- Any successful schedule sufficiently near capacity at height 12
still succeeds when every full turn is deleted. -/
theorem strip_turns (hi : independent ps)
    (hd : (m-1).choose ((m-1)/2) + 4 ≤ ps.length)
    {p : Fin m → Fin ps.length → ℕ} (h : separates ps 6 p) :
    (∀ l i, p l i % 3 ≤ 1) ∧ separates ps 6 (fun l i => p l i % 3) := by
  have hw := visitSet_witnesses ((must_cover hi (by decide) h).coversThin
    (by decide) (by decide +kernel) (by decide +kernel))
  have bits := forced_bits hw (by omega)
  refine ⟨?_,?_⟩
  · intro l i
    rw [bits]
    unfold binaryPlan
    split <;> decide
  · rw [show (fun l i => p l i % 3) = binaryPlan (visitSet p) from funext fun l => funext (bits l)]
    exact binary_exact hi (by omega) hw fun l => by
      have hx := (row_bounds hw l).2
      omega

#print axioms unmarked_visits
#print axioms forced_bits
#print axioms strip_turns
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
