import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchPolygon
import Mathlib.Tactic.NormNum

noncomputable section
namespace PrimeOrb.Web29

open Finset
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

variable {N : ℕ} {X : Space}

abbrev WebPorts (V : Web N X) := ∀ e : Edge N, Label (V.d e)

def e01 : Edge 4 := ⟨0,1,by decide,by decide⟩
def e12 : Edge 4 := ⟨1,2,by decide,by decide⟩
def e23 : Edge 4 := ⟨2,3,by decide,by decide⟩
def e03 : Edge 4 := ⟨0,3,by decide,by decide⟩
def e02 : Edge 4 := ⟨0,2,by decide,by decide⟩
def e13 : Edge 4 := ⟨1,3,by decide,by decide⟩

theorem classify (e : Edge 4) :
    e = e01 ∨ e = e12 ∨ e = e23 ∨ e = e03 ∨ e = e02 ∨ e = e13 ∨ e.src = e.tgt := by
  rcases e with ⟨a,b,hab,hb⟩
  simp only [e01,e12,e23,e03,e02,e13,Edge.mk.injEq]
  omega

variable (V : Web 4 X)

abbrev Six := Label (V.d e01) × Label (V.d e12) × Label (V.d e23) ×
  Label (V.d e03) × Label (V.d e02) × Label (V.d e13)

def pack (p : WebPorts V) : Six V :=
  (p e01, p e12, p e23, p e03, p e02, p e13)

def unpack (p : Six V) : WebPorts V
  | ⟨0,1,_,_⟩ => p.1
  | ⟨1,2,_,_⟩ => p.2.1
  | ⟨2,3,_,_⟩ => p.2.2.1
  | ⟨0,3,_,_⟩ => p.2.2.2.1
  | ⟨0,2,_,_⟩ => p.2.2.2.2.1
  | ⟨1,3,_,_⟩ => p.2.2.2.2.2
  | _e => ⟨0, Nat.two_pow_pos _⟩

theorem pack_unpack (p : Six V) : pack V (unpack V p) = p := by
  rcases p with ⟨a,b,c,d,e,f⟩
  rfl

private theorem trivial_label {n : ℕ} (hn : n = 0) (x y : Label n) : x = y := by
  subst n
  have hx : x.val < 1 := x.isLt
  have hy : y.val < 1 := y.isLt
  exact Fin.ext (by omega)

variable (loops : ∀ e : Edge 4, e.src = e.tgt → V.d e = 0)
include loops

theorem unpack_pack (p : WebPorts V) : unpack V (pack V p) = p := by
  funext e
  rcases classify e with rfl | rfl | rfl | rfl | rfl | rfl | h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact trivial_label (loops e h) _ _

def portsEquiv : WebPorts V ≃ Six V where
  toFun := pack V
  invFun := unpack V
  left_inv := unpack_pack V loops
  right_inv := pack_unpack V

theorem cost_six (f : Edge 4 → ℕ) :
    V.cost f =
      V.d e01 * f e01 + (V.d e12 * f e12 + (V.d e23 * f e23 +
      (V.d e03 * f e03 + (V.d e02 * f e02 + V.d e13 * f e13)))) := by
  let S : Finset (Edge 4) := {e01,e12,e23,e03,e02,e13}
  have h : V.cost f = ∑ e ∈ S, V.d e * f e := by
    unfold Web.cost
    symm
    apply sum_subset (subset_univ _)
    intro e _ he
    have hl : e.src = e.tgt := by
      rcases classify e with rfl | rfl | rfl | rfl | rfl | rfl | h
      all_goals first | exact h | exact (he (by simp [S])).elim
    rw [loops e hl, zero_mul]
  rw [h]
  simp [S,e01,e12,e23,e03,e02,e13]

theorem cost_zero : V.cost (inc 0) = V.d e01 + V.d e03 + V.d e02 := by
  rw [cost_six V loops]
  norm_num [inc,e01,e12,e23,e03,e02,e13,add_assoc]

theorem cost_one : V.cost (inc 1) = V.d e01 + V.d e12 + V.d e13 := by
  rw [cost_six V loops]
  norm_num [inc,e01,e12,e23,e03,e02,e13,add_assoc]

theorem cost_two : V.cost (inc 2) = V.d e12 + V.d e23 + V.d e02 := by
  rw [cost_six V loops]
  norm_num [inc,e01,e12,e23,e03,e02,e13,add_assoc]

theorem cost_three : V.cost (inc 3) = V.d e23 + V.d e03 + V.d e13 := by
  rw [cost_six V loops]
  norm_num [inc,e01,e12,e23,e03,e02,e13,add_assoc]

omit loops in
theorem diagonal {k : ℕ} (h : Noncrossing (V.Fat k)) :
    min (V.d e02) (V.d e13) < k := by
  apply lt_of_not_ge
  intro hmin
  exact h 0 1 2 3 (by decide) (by decide) (by decide)
    ⟨e02,rfl,rfl,le_trans hmin (min_le_left ..)⟩
    ⟨e13,rfl,rfl,le_trans hmin (min_le_right ..)⟩

#print axioms classify
#print axioms portsEquiv
#print axioms cost_six
#print axioms cost_zero
#print axioms cost_one
#print axioms cost_two
#print axioms cost_three
#print axioms diagonal
end PrimeOrb.Web29


