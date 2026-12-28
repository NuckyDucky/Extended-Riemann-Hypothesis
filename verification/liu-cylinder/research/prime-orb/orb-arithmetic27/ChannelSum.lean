import ChannelFrame
import WingRange

/-! ## The price of two summands with a prescribed sum

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Channel
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

open OrbArithmetic.Sectors
open OrbArithmetic.Half (Frame)
variable {q : ℕ} {sa : ScaleParams} {s : Scale q sa} {r : ReadFrame}

lemma across (hr : Frame s r) : Cell.seg finalSite ≤ Cell.hull (anchors r) := by
  apply Cell.seg_le.mpr
  refine (Cell.mem_iff _).mpr fun P => ?_
  rcases le_total (P 1) 0 with down|up
  · have h : r.cell ≤ Cell.hull (anchors r) :=
      Cell.hull_le.mpr (fun _ hu => Cell.mem_hull (Finset.mem_union_left _ hu))
    exact (le_max_left _ _).trans ((hr.bottom P down).trans (Cell.support_mono h P))
  · have h : flipCell r.cell ≤ Cell.hull (anchors r) := by
      rintro _ ⟨z,hz,rfl⟩
      have u : r.cell ≤ flipCell (Cell.hull (anchors r)) := by
        refine Cell.hull_le.mpr fun z hz => ⟨reflY z,?_,reflY_reflY _⟩
        exact Cell.mem_hull (Finset.mem_union_right _ (Finset.mem_image_of_mem reflY hz))
      obtain ⟨u,hu,e⟩ := u hz
      rwa [← e,reflY_reflY]
    have e := hr.bottom (reflY P) (by simpa using up)
    rw [← flip_support,← adjoint,final_fixed] at e
    exact (le_max_left _ _).trans (e.trans (Cell.support_mono h P))

lemma width_reflected (r : ReadFrame) :
    (Cell.hull (r.anchors.image reflY)).width = r.cell.width := by
  rw [ReadFrame.cell,Cell.width_hull,Cell.width_hull]
  have h := flat_flip (s:=insert 0 r.anchors) (Finset.insert_nonempty ..)
  rw [Finset.image_insert,map_zero] at h
  convert h using 1 <;> exact congrArg Flat.width (Finset.ext fun _ => by simp)

variable {S U : Type} [AddCommGroup U]

/-- The second signal is chosen from the first and an answer label. -/
def other (w : S → U) (x : S × U) := w x.1 - x.2

def coupled (r : ReadFrame) (w : S → U) : View Plane (S × U) :=
  View.copies r.anchors Prod.snd ⊔ View.copies (r.anchors.image reflY) (other w)

variable [Finite S] [Nonempty S] [Finite U]

omit [Nonempty S] in
lemma upper {k : Type} [Field k] (G : ColdPrice k) (r : ReadFrame) (w : S → U) :
    G.center (coupled r w) ≤ 2*r.cell.width * log (Nat.card U) := by
  unfold coupled
  refine (G.center_sup_le ..).trans ?_
  refine (add_le_add (G.center_comap_le (View.copies r.anchors id) (Prod.snd : S × U → U))
    (G.center_comap_le (View.copies (r.anchors.image reflY) id) (other w))).trans ?_
  rw [Price.center_copies_width,Price.center_copies_width,width_reflected,ReadFrame.cell]
  exact le_of_eq (by ring)

/-- Once the answer is sent to the two anchor sets, either local value
and the answer determine the entire label. -/
lemma diagonal [Fact q.Prime] (J : ColdPrice (ZMod q))
    (hr : Frame s r) (w : S → U) :
    log (Nat.card S)/100 - overlap r * log (Nat.card U) ≤
      J.center (coupled r w ⊔ View.copy finalSite Prod.fst) - 2*r.cell.width * log (Nat.card U) := by
  let W := coupled r w ⊔ View.copy finalSite Prod.fst
  have held : W.center.HoldsOn (Cell.seg finalSite) (Prod.fst : S × U → S) := by
    rw [← Cell.hull_singleton]
    refine View.holdsOn_hull_iff.mpr ?_
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    exact View.Has.holds fun _ _ h => h.1.2 rfl
  have Jcost := J.center_reveal_width W Prod.fst _ (anchors r) held
  rw [sup_eq_right.mpr (across hr), Cell.width_seg, finalSite, norm_smul,
    norm_axis, Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/100)] at Jcost
  have full : View.copies (anchors r) (id : S × U → S × U) ≤
      W ⊔ View.copies (anchors r) Prod.fst := by
    intro u x y h hu
    have e : x.1 = y.1 := h.2 hu
    refine Prod.ext e ?_
    rcases Finset.mem_union.mp hu with ha|hb
    · exact h.1.1.1 ha
    · have he := h.1.1.2 hb
      change w x.1 - x.2 = w y.1 - y.2 at he
      rwa [e,sub_right_inj] at he
  have sPos : 0 < Nat.card S := Nat.card_pos
  have uPos : 0 < Nat.card U := Nat.card_pos
  have lo := (J.center_mono full).trans Jcost
  rw [Price.center_copies_width,Nat.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity)] at lo
  unfold W at lo
  unfold overlap
  linear_combination lo

/-- Restrict only the view carrying the answer. The original label space,
the anchor views and both summands remain fixed for every report. -/
lemma initial [Fact q.Prime] {k : Type} [Field k] (G : ColdPrice k) (J : ColdPrice (ZMod q))
    (hr : Frame s r) (w : S → U) {X : Type} (f : S → X) :
    log (Nat.card (Set.range f))/100 - overlap r * log (Nat.card U) ≤
      J.center (coupled r w ⊔ View.copy finalSite (f ∘ Prod.fst)) - G.center (coupled r w) := by
  choose rep right using (fun x : Set.range f => x.property)
  let g : Set.range f × U → S × U := fun z => (rep z.1,z.2)
  let V := coupled r w ⊔ View.copy finalSite (f ∘ Prod.fst)
  have restrict : coupled r (w ∘ rep) ⊔ View.copy finalSite Prod.fst ≤ V.comap g := by
    intro t x y h
    refine ⟨h.1,fun ht => Subtype.ext ?_⟩
    have e : f (rep x.1) = f (rep y.1) := h.2 ht
    rwa [right,right] at e
  have lo := (J.center_mono restrict).trans (J.center_comap_le V g)
  unfold V at lo
  linear_combination diagonal J hr (w ∘ rep) + upper G r w + lo

#print axioms across
#print axioms width_reflected
#print axioms diagonal
#print axioms initial
end OrbArithmetic.Channel
