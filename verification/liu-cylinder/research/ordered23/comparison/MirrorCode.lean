import MirrorCone
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CircuitOps
/- The permuted vector may be encoded conditional on Y, since the
mirror tip belongs to Kin. See OpenAI math Resonance/Geometry/Defs,
Resonance/CircuitOps and Label/Reveal, Apache-2.0. -/
noncomputable section
namespace Mirror23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open OAI.NumberTheory.Transcendence.Tensor
open Real MeasureTheory
open scoped Classical RealInnerProductSpace

variable {q n : ℕ} [Fact q.Prime] {p : Params q} {E : Type} [Finite E] [Nonempty E]
    {V : View Plane E} (s : Setup p V n (ZMod q)) (J : ColdPrice (ZMod q))

omit [Fact q.Prime] in
lemma wide (p : Params q) : 10000 ≤ p.W := by
  have a : 10000 ≤ p.B := by linarith [p.B_ge]
  exact a.trans (le_self_pow₀ (by linarith) (by decide : 5000 ≠ 0))

omit [Fact q.Prime] in
lemma left_mem (p : Params q) : base (-p.W) ∈ p.Kcom := by
  apply Cell.mem_hull
  simp [Params.common,base]

lemma inside {U : Cell} {w : ℝ} (hw : 10000 ≤ w) (a : base (-w) ∈ U)
    (b : (!₂[w,w] : Plane) ∈ U) : tip ∈ U := by
  have pos : 0 < w := by linarith
  have t := U.convex a b (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  have r := U.convex t U.zero_mem (by positivity : 0 ≤ (3:ℝ)/w)
    (sub_nonneg.mpr ((div_le_one pos).mpr (by linarith)) : 0 ≤ 1 - (3:ℝ)/w) (by ring)
  rw [smul_zero,add_zero] at r
  apply (show ∀ x : Plane, tip = x → x ∈ U → tip ∈ U from fun _ e hr => e.symm ▸ hr) _ _ r
  ext j
  fin_cases j <;> simp [tip,base] <;> field_simp; ring

omit [Fact q.Prime] in
theorem tip_mem (p : Params q) : tip ∈ p.Kin := by
  have a := p.Kcom_le_Kin (left_mem p)
  have b : (!₂[p.W,p.W] : Plane) ∈ p.Kin := by
    apply Cell.mem_hull
    simp [Params.Kinsites,Params.K0sites]
  exact inside (wide p) a b

def input (e : E) := Function.swap s.Y e
def output (e : E) := Function.swap s.b e

omit [Fact q.Prime] [Finite E] [Nonempty E] in
theorem held_input : V.center.Holds tip (input s) :=
  View.Holds.pi (x := s.Y) fun j => s.hY j _ (tip_mem p)

theorem conditional_code {X : Type} [Finite X] (z : E → X)
    (known : V.center.HoldsOn p.Kcom z)
    (decode : ∀ e f, input s e = input s f → z e = z f → output s e = output s f)
    (h : s.MirrorBudget J) :
    n * (log q * c - (p.B^110)⁻¹) ≤ bill (-p.W) * log (Nat.card X) := by
  let W := V ⊔ View.copy tip z
  have hz : W.center.Holds tip z :=
    (View.has_copy _ _).holds.mono (le_sup_right.trans W.le_center)
  have ho : W.center.Holds tip (output s) :=
    ((held_input s).mono (View.center_mono le_sup_left)).combine hz decode
  have cost := J.center_reveal_width V z (Cell.seg (base (-p.W))) {tip}
    (known.subset (Cell.seg_le.mpr (left_mem p)))
  rw [View.copies_singleton,Cell.hull_singleton] at cost
  have m : J.center (V ⊔ View.copy tip (output s)) ≤ J.center W :=
    (J.center_mono (sup_le_sup (show V ≤ W from le_sup_left)
      (le_refl (View.copy tip (output s))))).trans_eq (J.center_sup_copy ho)
  change _ ≤ J.center (V ⊔ View.copy tip (output s)) - J.center V at h
  rw [exact_cone] at h
  unfold W at m
  unfold bill
  linarith only [cost,m,h]

theorem pair_code {X : Type} [Finite X] (z : E → X)
    (enc : ∀ e f, input s e = input s f → output s e = output s f → z e = z f)
    (dec : ∀ e f, input s e = input s f → z e = z f → output s e = output s f)
    (h : s.MirrorBudget J) :
    n * (log q * c - (p.B^110)⁻¹) ≤ bill (-p.W) * log (Nat.card X) := by
  refine conditional_code s J z ?_ dec h
  intro t ht
  have x : V.center.Holds t (input s) :=
    View.Holds.pi (x := s.Y) fun j => s.hY j _ (p.Kcom_le_Kin ht)
  have y : V.center.Holds t (output s) :=
    View.Holds.pi (x := s.b) fun j => s.held_b j _ ht
  exact x.combine y enc

#print axioms tip_mem
#print axioms conditional_code
#print axioms pair_code
end Mirror23
