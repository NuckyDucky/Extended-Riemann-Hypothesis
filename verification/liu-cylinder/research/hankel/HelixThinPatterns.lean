import HelixFeasible

/-! One copy of each constrained residue on arbitrarily many axes. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- A digit pattern containing at most one zero and at most one two.
When both sets are occupied they must occur on different axes. -/
def thinPattern (u : Fin d → Fin 3) : Prop :=
  ∀ r : Fin 3, r ≠ 1 → ∀ i j, u i = r → u j = r → i = j

theorem thinPattern_iff (u : Fin d → Fin 3) :
    thinPattern u ↔ ∀ r : Fin 3, r ≠ 1 → demand u r ≤ 1 := by
  have count (r : Fin 3) : demand u r = (univ.filter fun i => u i = r).card := by
    rw [demand,card_filter]
  constructor
  · intro h r hr
    rw [count,card_le_one]
    exact fun i hi j hj => h r hr i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · intro h r hr i j hi hj
    have hh := h r hr
    rw [count,card_le_one] at hh
    exact hh i (mem_filter.mpr ⟨mem_univ _,hi⟩) j (mem_filter.mpr ⟨mem_univ _,hj⟩)

theorem thinPattern.feasible_of_positive {u : Fin d → Fin 3} (h : thinPattern u)
    (h₀ : 0 < supply N 0) (h₂ : 0 < supply N 2) : feasible N u := by
  intro r hr
  apply ((thinPattern_iff u).mp h r hr).trans
  fin_cases r
  · exact h₀
  · exact (hr rfl).elim
  · exact h₂

theorem feasible.thinPattern_of_small {u : Fin d → Fin 3} (h : feasible N u)
    (h₀ : supply N 0 ≤ 1) (h₂ : supply N 2 ≤ 1) : thinPattern u := by
  apply (thinPattern_iff u).mpr
  intro r hr
  apply (h r hr).trans
  fin_cases r
  · exact h₀
  · exact (hr rfl).elim
  · exact h₂

/-- The pair (i,j) requests zero on i and two on j. Taking j=i
requests zero alone. All other coordinates have digit 1. -/
def pairWord (i j : Fin d) (x : Fin d) : Fin 3 :=
  if x = i then 0 else if x = j then 2 else 1

theorem pairWord_thin (i j : Fin d) : thinPattern (pairWord i j) := by
  intro r hr a b ha hb
  unfold pairWord at ha hb
  split_ifs at ha hb <;> grind

theorem empty_on_other {i j x : Fin d} (h : pairWord i j x ≠ 1) : x = i ∨ x = j := by
  by_contra! hh
  exact h (by simp [pairWord,hh.1,hh.2])

variable {ι : Type*}

/-- The phase designs needed at the first height with both scarce digits. -/
def coversThin (q : ι → Fin d → ℕ) : Prop :=
  ∀ u : Fin d → Fin 3, thinPattern u → ∃ l, ∀ i, u i ≠ missed (q l i)

theorem covers.coversThin {q : ι → Fin d → ℕ} (h : covers N q)
    (hn : 0 < N) (h₀ : 0 < supply N 0) (h₂ : 0 < supply N 2) : coversThin q :=
  fun u hu => (cover_criterion hn q).mp h u (hu.feasible_of_positive h₀ h₂)

theorem coversThin.covers {q : ι → Fin d → ℕ} (h : coversThin q)
    (hn : 0 < N) (h₀ : supply N 0 ≤ 1) (h₂ : supply N 2 ≤ 1) : covers N q :=
  (cover_criterion hn q).mpr fun u hu => h u (hu.thinPattern_of_small h₀ h₂)

#print axioms thinPattern_iff
#print axioms pairWord_thin
#print axioms covers.coversThin
#print axioms coversThin.covers
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
