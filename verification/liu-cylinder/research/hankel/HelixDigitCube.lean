import HelixFeasible

/-! The three-axis question depends on two integers. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


/-- The number of occurrences of a digit in a three-axis configuration. -/
def usesDigit (r a b c : Fin 3) : ℕ :=
  (if a = r then 1 else 0) + (if b = r then 1 else 0) + (if c = r then 1 else 0)

theorem feasible_three (N : ℕ) (u : Fin 3 → Fin 3) :
    feasible N u ↔
      usesDigit 0 (u 0) (u 1) (u 2) ≤ supply N 0 ∧
      usesDigit 2 (u 0) (u 1) (u 2) ≤ supply N 2 := by
  have eq (r : Fin 3) : demand u r = usesDigit r (u 0) (u 1) (u 2) := by
    rw [demand,Fin.sum_univ_three,usesDigit,add_assoc]
  constructor
  · intro h
    rw [← eq,← eq]
    exact ⟨h 0 (by decide),h 2 (by decide)⟩
  · intro h r hr
    rw [eq]
    fin_cases r
    · exact h.1
    · exact (hr rfl).elim
    · exact h.2

variable {ι : Type*}

/-- Constrain only the two counts. This lets us reuse every covering or
obstruction on a smaller cube of possibilities. -/
def coversDigits (k s : ℕ) (q : ι → Fin 3 → ℕ) : Prop :=
  ∀ a b c : Fin 3, usesDigit 0 a b c ≤ k → usesDigit 2 a b c ≤ s → ∃ l, hits (q l) a b c

theorem covers_three (hn : 0 < N) (q : ι → Fin 3 → ℕ) :
    covers N q ↔ coversDigits (supply N 0) (supply N 2) q := by
  rw [cover_criterion hn]
  constructor
  · intro h a b c h₀ h₂
    obtain ⟨l,hl⟩ := h ![a,b,c] ((feasible_three _ _).mpr ⟨h₀,h₂⟩)
    exact ⟨l,hl 0,hl 1,hl 2⟩
  · intro h u hu
    obtain ⟨h₀,h₂⟩ := (feasible_three _ _).mp hu
    obtain ⟨l,hl⟩ := h _ _ _ h₀ h₂
    refine ⟨l,?_⟩
    intro i
    fin_cases i
    · exact hl.1
    · exact hl.2.1
    · exact hl.2.2

theorem coversDigits.restrict {k s k' s' : ℕ} {q : ι → Fin 3 → ℕ} (h : coversDigits k s q)
    (hk : k' ≤ k) (hs : s' ≤ s) : coversDigits k' s' q :=
  fun a b c h₀ h₂ => h a b c (h₀.trans hk) (h₂.trans hs)

#print axioms feasible_three
#print axioms covers_three
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
