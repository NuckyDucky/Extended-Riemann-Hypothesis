import HelixVisitSets
import Mathlib.Combinatorics.SetFamily.LYM

/-! A bound on the number of axes for arbitrary ternary visits. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ι : Type*} {F : Fin d → Finset ι}

theorem witnesses.not_subset (h : witnesses F) {i j : Fin d} (hij : i ≠ j) : ¬ F i ⊆ F j := by
  obtain ⟨l,hi,hj⟩ := h i j hij
  exact fun hh => hj (hh hi)

theorem witnesses.injective (h : witnesses F) : Function.Injective F := by
  intro i j he
  by_contra hij
  exact h.not_subset hij (le_of_eq he)

open scoped Classical in
theorem witnesses.antichain (h : witnesses F) :
    IsAntichain (· ⊆ ·) (↑(univ.image F) : Set (Finset ι)) := by
  classical
  intro x hx y hy hxy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact h.not_subset (fun he => hxy (congrArg F he))

variable [Fintype ι]

/-- m fixed visits can label at most the middle binomial coefficient
many axes whenever both kinds of prime factors occur. -/
theorem coversThin.sperner {q : ι → Fin d → ℕ} (h : coversThin q) :
    d ≤ (Fintype.card ι).choose (Fintype.card ι / 2) := by
  classical
  have hw := visitSet_witnesses h
  have hs := hw.antichain.sperner
  rwa [card_image_of_injective _ hw.injective,card_univ,Fintype.card_fin] at hs

theorem visit_bound {ps : List ℕ} (hi : independent ps) (hn : 0 < N)
    (h₀ : 0 < supply N 0) (h₂ : 0 < supply N 2)
    {q : ι → Fin ps.length → ℕ} (h : separates ps N q) :
    ps.length ≤ (Fintype.card ι).choose (Fintype.card ι / 2) :=
  ((must_cover hi hn h).coversThin hn h₀ h₂).sperner

#print axioms witnesses.antichain
#print axioms coversThin.sperner
#print axioms visit_bound
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
