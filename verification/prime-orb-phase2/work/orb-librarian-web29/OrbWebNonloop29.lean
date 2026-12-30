import OrbWeb29

noncomputable section
namespace PrimeOrb.Web29
open Finset
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 800000

variable {N : ℕ} {X : Space}

abbrev NonloopPorts (V : Web N X) :=
  ∀ e : {e : Edge N // e.src ≠ e.tgt}, Label (V.d e.val)

variable (V : Web 4 X)

def packNonloop (p : NonloopPorts V) : Six V :=
  (p ⟨e01,by decide⟩, p ⟨e12,by decide⟩, p ⟨e23,by decide⟩,
   p ⟨e03,by decide⟩, p ⟨e02,by decide⟩, p ⟨e13,by decide⟩)

def unpackNonloop (p : Six V) : NonloopPorts V := fun e => unpack V p e.val

/-- Restricting the port domain removes all assumptions on loop widths. -/
def nonloopEquiv : NonloopPorts V ≃ Six V where
  toFun := packNonloop V
  invFun := unpackNonloop V
  left_inv p := by
    funext e
    rcases e with ⟨e,he⟩
    rcases classify e with rfl | rfl | rfl | rfl | rfl | rfl | h
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (he h).elim
  right_inv p := pack_unpack V p

def e00 : Edge 4 := ⟨0,0,by decide,by decide⟩
def e11 : Edge 4 := ⟨1,1,by decide,by decide⟩
def e22 : Edge 4 := ⟨2,2,by decide,by decide⟩
def e33 : Edge 4 := ⟨3,3,by decide,by decide⟩

private theorem all_edges : (univ : Finset (Edge 4)) =
    {e01,e12,e23,e03,e02,e13,e00,e11,e22,e33} := by
  ext e
  rcases e with ⟨a,b,hab,hb⟩
  simp [e01,e12,e23,e03,e02,e13,e00,e11,e22,e33]
  omega

/-- Each loop is counted at both its source and its target. -/
theorem degrees :
    V.cost (inc 0) = V.d e01 + V.d e03 + V.d e02 + 2 * V.d e00 ∧
    V.cost (inc 1) = V.d e01 + V.d e12 + V.d e13 + 2 * V.d e11 ∧
    V.cost (inc 2) = V.d e12 + V.d e23 + V.d e02 + 2 * V.d e22 ∧
    V.cost (inc 3) = V.d e23 + V.d e03 + V.d e13 + 2 * V.d e33 := by
  unfold Web.cost
  simp only [all_edges]
  norm_num [inc,e01,e12,e23,e03,e02,e13,e00,e11,e22,e33,add_assoc,Nat.mul_comm]

theorem cost_zero_le : V.d e01 + V.d e03 + V.d e02 ≤ V.cost (inc 0) := by
  rw [(degrees V).1]
  exact Nat.le_add_right .. 

theorem cost_one_le : V.d e01 + V.d e12 + V.d e13 ≤ V.cost (inc 1) := by
  rw [(degrees V).2.1]
  exact Nat.le_add_right ..

theorem cost_two_le : V.d e12 + V.d e23 + V.d e02 ≤ V.cost (inc 2) := by
  rw [(degrees V).2.2.1]
  exact Nat.le_add_right ..

theorem cost_three_le : V.d e23 + V.d e03 + V.d e13 ≤ V.cost (inc 3) := by
  rw [(degrees V).2.2.2]
  exact Nat.le_add_right ..

#print axioms nonloopEquiv
#print axioms degrees
#print axioms cost_zero_le
#print axioms cost_one_le
#print axioms cost_two_le
#print axioms cost_three_le
end PrimeOrb.Web29
