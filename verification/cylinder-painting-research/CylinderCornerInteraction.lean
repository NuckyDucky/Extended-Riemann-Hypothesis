import PrimeHornFrobenius
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic

/-! Original integral marks i-j, j+k, -k-i and the actual displayed
Frobenius move. Three times H(g) is integral, so no rounding is used.
The formula is the one in docs/proofs/cylinder-corner-interactions.md. -/
namespace PrimeHorn.InnerPaint
open scoped Quaternion
noncomputable section

private instance : DecidableEq (Quaternion ℤ) := fun a b =>
  decidable_of_iff (Quaternion.equivProd ℤ a = Quaternion.equivProd ℤ b)
    (Quaternion.equivProd ℤ).injective.eq_iff

def marks : Fin 3 → Quaternion ℤ :=
  ![⟨0,1,-1,0⟩,⟨0,0,1,1⟩,⟨0,-1,0,-1⟩]

def interaction (g : Move) : Quaternion ℤ :=
  if g = .ramified then 0 else
    -(marks (g.mapSlot 0)*star (marks 0)+
      marks (g.mapSlot 1)*star (marks 1)+
      marks (g.mapSlot 2)*star (marks 2))

theorem interaction_table :
    interaction .fixed = ⟨-6,0,0,0⟩ ∧
    interaction .turn = ⟨3,3,3,-3⟩ ∧
    interaction .reverseTurn = ⟨3,-3,-3,3⟩ ∧
    interaction .swap = 0 ∧ interaction .ramified = 0 := by decide +kernel

theorem interaction_scalar (g : Move) :
    (interaction g).re = 3*g.coefficient := by
  cases g <;> decide +kernel

theorem interaction_normal_line (g : Move) :
    (interaction g).imI = (interaction g).imJ ∧
    (interaction g).imK = -(interaction g).imI := by
  cases g <;> decide +kernel

theorem opposite_cycles_same_scalar :
    (interaction .turn).re = (interaction .reverseTurn).re ∧
    (interaction .turn).imJ = -(interaction .reverseTurn).imJ ∧
    (interaction .turn).imJ ≠ 0 := by decide +kernel

def primeMark (p : ℕ) : Quaternion ℤ := interaction (cubicMove p)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem prime829_mark : primeMark 829 = ⟨-6,0,0,0⟩ := by
  have h : cubicMove 829 = .fixed := by decide +kernel
  rw [primeMark,h,interaction_table.1]

end
end PrimeHorn.InnerPaint

#print axioms PrimeHorn.InnerPaint.interaction_table
#print axioms PrimeHorn.InnerPaint.interaction_scalar
#print axioms PrimeHorn.InnerPaint.interaction_normal_line
#print axioms PrimeHorn.InnerPaint.opposite_cycles_same_scalar
#print axioms PrimeHorn.InnerPaint.prime829_mark
