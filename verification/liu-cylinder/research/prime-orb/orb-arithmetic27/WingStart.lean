import WingCircuit
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Foundation

/-! ## Initial labels for a widened read

Adapted from Resonance/Integration/Foundation, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Reuse the original labels, numerical tuning and representatives. All extra copies use the modified cell.
-/
noncomputable section
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
attribute [local irreducible] OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.count OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.W OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.extent


open Filter NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
open Initial
namespace Entry

/-!
## The initial tensor before constructing a pulse

Independent labels as in the mirror bound, times one more independent
vector. When applying the birth cost estimates we'll keep track of the
price in three variants:

* the tensor itself;
* with copies of the added vector (`extra`);
* with the reveal from the mirror bound as well.

We also define the toll for such extra copies, a difference of widths.
-/

open Reflection.Mirror

variable {q : ℕ} (p : Params q) (n : ℕ)

/-- Initial state before extensions. -/
abbrev start [Fact q.Prime] : Birth.State where
  E := Labels q n
  view := (baseView q n p.Ssites p.inputs₀).prod (View.copies p.inputs₀ id)

variable {n}

/-- Variant with extra copies of `A`. -/
def extra (D : Finset Plane) : View Plane (Labels q n) :=
  View.copies D Prod.snd

/-- Toll per lane for extra copies of `A`. -/
def toll (D : Finset Plane) : ℝ :=
  Real.log q * ((p.inputCell ⊔ Cell.hull D).width - p.inputCell.width)

/-- Revealing the mirror vector at (-η,1). -/
def reveal : View Plane (Labels q n) :=
  View.copy !₂[-p.eta, 1] (permuted ∘ Prod.fst)

lemma extra_empty : extra (q := q) (n := n) ∅ = ⊥ := by
  ext
  simp [extra]

lemma toll_empty : toll p ∅ = 0 := by
  rw [toll, Cell.hull_empty, show (0 : Cell) = ⊥ from rfl, sup_bot_eq, sub_self, mul_zero]

variable (n)

lemma holds_ctrl [Fact q.Prime] : (start p n).center.HoldsOn p.S ctrl := by
  rw [Params.S, Cell.coe_hull]
  exact .convexHull (.insert_zero fun _ hx ↦ .actual fun _ _ h ↦ h.1.1.2 hx)

lemma held_input {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
    (p : Params Q.q) : Held (start p n).view p.inputCell (input Q) := by
  intro i
  rw [Params.inputCell, Cell.coe_hull]
  refine .convexHull (.insert_zero fun _ hx ↦ .actual ?_)
  intro e e' h
  have hy : e.1.1 = e'.1.1 := h.1.1.1 hx
  have ha : e.2 = e'.2 := h.1.2 hx
  simp only [input, hy, ha]

variable [Fact q.Prime]
open scoped Classical

lemma start_extra (D : Finset Plane) :
    ((start p n).view ⊔ extra D : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.inputs₀).prod (View.copies (p.inputs₀ ∪ D) id) := by
  ext
  simp only [extra, View.rel_sup, View.rel_prod, View.rel_copies, Finset.mem_union,
    or_imp, and_assoc, id_eq]

lemma start_extra_reveal (D : Finset Plane) :
    ((start p n).view ⊔ extra D ⊔ reveal p : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.inputs₀ ⊔ View.copy !₂[-p.eta, 1] permuted).prod
        (View.copies (p.inputs₀ ∪ D) id) := by
  rw [start_extra]
  ext
  simp only [reveal, View.rel_sup, View.rel_prod, View.rel_copy, Function.comp_apply]
  exact and_right_comm

end Entry

#print axioms Entry.start_extra_reveal
#print axioms Entry.held_input
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
