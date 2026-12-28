import SectorPair

/-! ## Two opposite frames recover a summand from the same total

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Sectors
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

def depth (P : Plane) := max ⟪finalSite,P⟫ 0

lemma lower_half {r : ReadFrame} (hr : r.Good) {P : Plane} (down : P 1 ≤ 0) :
    depth P ≤ r.cell.support P := by
  unfold depth
  refine max_le ?_ (r.cell.support_nonneg_apply P)
  rw [finalSite,real_inner_smul_left,axis_inner]
  by_cases pos : 0 < P 0
  · let x := (P 0)⁻¹ • P
    have hx : x 0 = 1 := by simp [x,pos.ne']
    have hy : x 1 ≤ 0 := by
      change (P 0)⁻¹ * P 1 ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr pos.le) down
    rcases hr.placement (Momentum.of x) (by simp [hx]) with ⟨u,hu,h⟩|⟨y,inside,eq,one,_⟩
    · rw [Momentum.of_coord,EReal.coe_lt_coe_iff] at h
      unfold x at h
      rw [real_inner_smul_right,← div_eq_inv_mul,lt_div_iff₀ pos] at h
      have support := r.cell.inner_le_support (Cell.mem_hull hu) P
      linarith
    · have eqy : x 1 = y 1 := by
        have h := congrArg Momentum.r eq
        simpa using h
      exact False.elim (by linarith only [inside.2.1,one,eqy,hy])
  · linarith only [pos,r.cell.support_nonneg_apply P]

lemma opposite {r t : ReadFrame} (hr : r.Good) (ht : t.Good) (P : Plane) :
    depth P ≤ r.cell.support P ∨ depth P ≤ (flipCell t.cell).support P := by
  rcases le_total (P 1) 0 with h|h
  · exact Or.inl (lower_half hr h)
  · right
    rw [flip_support]
    have e : depth (reflY P) = depth P := by
      unfold depth
      rw [← adjoint,final_fixed]
    rw [← e]
    exact lower_half ht (by simpa using h)

variable {E : Type} {V : View Plane E} {q j : ℕ}
    {x y : E → ZMod (q^j)} {D D' : Cell}

lemma recover (cover : ∀ P : Plane, depth P ≤ D.support P ∨ depth P ≤ D'.support P)
    (hx : V.center.HoldsOn D x) (hy : V.center.HoldsOn D' y)
    (total : V.Knows q (x+y) depth) : V.Knows q x depth := by
  have both := total.add_inf (View.HoldsOn.knows (q:=q) hy).neg
  rw [add_neg_cancel_right] at both
  apply ((View.HoldsOn.knows (q:=q) hx).sup both).weaken
  intro P
  rcases cover P with h | h
  · exact le_sup_of_le_left h
  · exact le_sup_of_le_right (le_inf le_rfl h)

#print axioms lower_half
#print axioms opposite
#print axioms recover
end OrbArithmetic.Sectors
