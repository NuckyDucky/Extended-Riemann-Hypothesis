import CylinderCornerLocal
import CylinderCornerSlots

namespace PrimeHorn.InnerPaint
open scoped Quaternion
noncomputable section

theorem actual_swap_slots :
    slotsBefore 827 = [1,0,2] ∧ slotsBefore 839 = [2,0,1] ∧
      cubicMove 827 = .swap ∧ cubicMove 839 = .swap :=
  certified_swap_slots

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

#print axioms PrimeHorn.InnerPaint.actual_swap_slots
#print axioms PrimeHorn.InnerPaint.swap_827_839_channels
