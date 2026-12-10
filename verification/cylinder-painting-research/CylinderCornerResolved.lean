import CylinderCornerInteraction
import Mathlib.Tactic

/-! Preserve the individual terms of the original three-corner interaction.
Their sum is exactly the historical aggregate; no new scalar is assigned
to a prime. A zero aggregate can hide two opposite moving corners. -/
namespace PrimeHorn.InnerPaint
open scoped Quaternion
noncomputable section

private instance : DecidableEq (Quaternion ℤ) := fun a b =>
  decidable_of_iff (Quaternion.equivProd ℤ a = Quaternion.equivProd ℤ b)
    (Quaternion.equivProd ℤ).injective.eq_iff

def cornerInteraction (g : Move) (t : Fin 3) : Quaternion ℤ :=
  if g = .ramified then 0 else -(marks (g.mapSlot t)*star (marks t))

theorem corner_interaction_recombine (g : Move) :
    cornerInteraction g 0+cornerInteraction g 1+cornerInteraction g 2 =
      interaction g := by
  cases g <;> decide +kernel

theorem swap_three_terms :
    cornerInteraction .swap 0 = ⟨-2,0,0,0⟩ ∧
    cornerInteraction .swap 1 = ⟨1,1,1,-1⟩ ∧
    cornerInteraction .swap 2 = ⟨1,-1,-1,1⟩ := by
  decide +kernel

theorem turns_three_terms :
    (∀ t : Fin 3, cornerInteraction .turn t = ⟨1,1,1,-1⟩) ∧
    (∀ t : Fin 3, cornerInteraction .reverseTurn t = ⟨1,-1,-1,1⟩) := by
  decide +kernel

/-- The sum of the three imaginary components cancels at the swap.
The difference between the moving corners is nonzero. -/
theorem swap_hidden_difference :
    interaction .swap = 0 ∧
    cornerInteraction .swap 1-cornerInteraction .swap 2 =
      ⟨0,2,2,-2⟩ := by decide +kernel

/-- The original chronological slot order, rather than a freshly relabeled
triangle at each prime. No arbitrary direction is fitted to the data. -/
def chronologicalCorner (p : ℕ) (label : Fin 3) : Quaternion ℤ :=
  cornerInteraction (cubicMove p) ((slotsBefore p)[label.val]?.getD 0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
theorem actual_swap_slots :
    slotsBefore 827 = [1,0,2] ∧ slotsBefore 839 = [2,0,1] ∧
      cubicMove 827 = .swap ∧ cubicMove 839 = .swap := by decide +kernel

theorem swap_827_839_channels :
    chronologicalCorner 827 0 = ⟨1,1,1,-1⟩ ∧
    chronologicalCorner 827 1 = ⟨-2,0,0,0⟩ ∧
    chronologicalCorner 827 2 = ⟨1,-1,-1,1⟩ ∧
    chronologicalCorner 839 0 = ⟨1,-1,-1,1⟩ ∧
    chronologicalCorner 839 1 = ⟨-2,0,0,0⟩ ∧
    chronologicalCorner 839 2 = ⟨1,1,1,-1⟩ := by
  obtain ⟨h827,h839,g827,g839⟩ := actual_swap_slots
  simp [chronologicalCorner,h827,h839,g827,g839,swap_three_terms]

end
end PrimeHorn.InnerPaint

#print axioms PrimeHorn.InnerPaint.corner_interaction_recombine
#print axioms PrimeHorn.InnerPaint.swap_three_terms
#print axioms PrimeHorn.InnerPaint.turns_three_terms
#print axioms PrimeHorn.InnerPaint.swap_hidden_difference
#print axioms PrimeHorn.InnerPaint.actual_swap_slots
#print axioms PrimeHorn.InnerPaint.swap_827_839_channels
