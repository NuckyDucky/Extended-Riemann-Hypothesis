import WidthCylinder

/-! ## The exact price of a grouped observation

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open scoped Classical
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

variable {K Y X : Type} [Field K] [Finite Y] {v : AbsoluteValue K ℝ}
  (J : PlanePrice v) (a : Finset Plane)

def board (a : Finset Plane) (f : Y → X) : View Plane Y :=
  View.copies a (id : Y → Y) ⊔ View.copy finalSite f

abbrev width (a : Finset Plane) := (Cell.hull a).width
abbrev wide (a : Finset Plane) := width (insert finalSite a)

abbrev Piece (f : Y → X) (i : X) := {y // f y = i}

private lemma price_piece (f : Y → X) (onto : Function.Surjective f) (i : X) :
    J.cost (board a f).center (fun y => if f y = i then 1 else 0) =
      ↑(width a * log (Nat.card (Piece f i))) := by
  let inc : Piece f i → Y := Subtype.val
  have : Nonempty (Piece f i) := by obtain ⟨y,h⟩ := onto i; exact ⟨y,h⟩
  have h₁ : (fun y => if f y = i then (1:K) else 0) = View.push inc 1 := by
    funext y
    split
    next h =>
      exact (View.push_injective inc Subtype.val_injective 1 ⟨y,h⟩).symm
    next h =>
      exact (View.push_of_notMem inc 1 (by rintro ⟨x,rfl⟩; exact h x.property)).symm
  have h₂ : (board a f).center.comap inc =
      (View.copies a (id : Piece f i → Piece f i)).center := by
    ext u y z
    simp only [board, View.rel_comap, View.rel_center, View.rel_sup, View.rel_copies, View.rel_copy,
      id_eq, inc, y.property, z.property, Subtype.val_inj, implies_true, and_true]
  rw [h₁, ← J.cost_comap, h₂, ← J.coe_center, J.center_copies_width]

lemma spectrum [Nonempty Y] [Fintype X] (f : Y → X) (onto : Function.Surjective f) :
    ↑(J.center (board a f)) =
      soft (wide a) (fun i => ↑(width a * log (Nat.card (Piece f i)))) := by
  let V := (board a f).center
  let T : X → Y → K := fun i y => if f y = i then 1 else 0
  have sum : (1 : Y → K) = ∑ i, T i := by funext y; simp [T]
  have price : (fun i => ↑(width a * log (Nat.card (Piece f i))) : X → WithBot ℝ) =
      fun i => J.cost V (T i) := funext fun i => (price_piece J a f onto i).symm
  rw [J.coe_center, sum, price]
  unfold wide width
  rw [Cell.width_hull, Price.cost, View.expand_sum]
  refine J.direct (by simp) ?_ ?_
  · rw [View.supp_layout]
    refine (View.supp_center _).trans ?_
    rw [board,View.supp_sup]
    intro u h
    simp only [Finset.mem_coe, Finset.mem_insert]
    rcases h with (h|h)|h
    · exact Or.inr (Or.inr (View.supp_copies _ _ h))
    · exact Or.inr (Or.inl (View.supp_copy _ _ h))
    · exact Or.inl h
  · intro u hu i j x y h hx hy
    obtain ⟨x,rfl,hxi⟩ := V.expand_apply_ne_zero hx
    obtain ⟨y,rfl,hyj⟩ := V.expand_apply_ne_zero hy
    have hv := (V.rel_layout_encode _ _ _).mp h
    have hi : f x = i := by by_contra h'; simp [T,h'] at hxi
    have hj : f y = j := by by_contra h'; simp [T,h'] at hyj
    rw [← hi,← hj]
    simp only [Finset.mem_insert] at hu
    rcases hu with h0|hu
    · exact congrArg f (hv.2 h0)
    rcases hu with h1|h2
    · exact hv.1.2 h1
    exact congrArg f (hv.1.1 h2)

#print axioms spectrum
end OrbArithmetic.Spectrum
