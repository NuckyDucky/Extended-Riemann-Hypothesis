import OrientationLift
/- Exact residual cost for independent visible and hidden labels.
Uses OpenAI math Label/CenteredPrice, Label/Reveal and Label/Convexity. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField
variable {Q : DigitPrime K} {P : ScaleParams} {s : Scale Q.q P} {C : ℕ}
    {L ι : Type} [Finite L] [Nonempty L] [Fintype ι] {n : ℕ} [NeZero n]
    {V : View Plane L} {lows : ι → Low Q L} {y : Fin n → L → 𝓞 K}
    {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (pf : H.ProductFormulaAt i) (J : ColdPrice (ZMod Q.q))
    (red : Extraction.IsReduction (H.global i) Q.res J)


variable {X D R k : Type} [Field k]
  [Finite X] [Nonempty X] [Finite D] [Nonempty D]
  (M : ColdPrice k) (S : Finset Plane) (u : Plane)

def shown (S : Finset Plane) (u : Plane) (x : X × D → R) :=
  View.copies S x ⊔ View.copy u Prod.fst

/-- Knowing the visible coordinate at the destination leaves exactly
the width cost of the independent hidden coordinate. -/
theorem exact_hidden {x : X × D → R} (hx : Function.Injective x) :
    M.center (shown S u x ⊔ View.copy u x) - M.center (shown S u x) =
      ((Cell.hull S ⊔ Cell.seg u).width - (Cell.hull S).width) * log (Nat.card D) := by
  let a := View.copies (insert u S) (id : X → X)
  let b := fun T : Finset Plane => View.copies T (id : D → D)
  have pre : shown S u x = a.prod (b S) := by
    apply View.ext
    intro t e f
    simp only [shown,a,b,View.rel_prod,View.rel_sup,View.rel_copy,View.rel_copies,
      Finset.mem_insert,id_eq,hx.eq_iff,Prod.ext_iff]
    tauto
  have post : shown S u x ⊔ View.copy u x = a.prod (b (insert u S)) := by
    apply View.ext
    intro t e f
    simp only [shown,a,b,View.rel_prod,View.rel_sup,View.rel_copy,View.rel_copies,
      Finset.mem_insert,id_eq,hx.eq_iff,Prod.ext_iff]
    tauto
  rw [post,pre,M.center_prod,M.center_prod]
  unfold b
  have join : Cell.hull (insert u S) = Cell.hull S ⊔ Cell.seg u := by
    rw [Cell.hull_eq_sup, Finset.sup_insert, ← Cell.hull_eq_sup, sup_comm]
  simp only [M.center_copies_width,join]
  ring

theorem sign_price {d : 𝓞 K} (hd : d ≠ 0) :
    M.center (shown S u (pack Q d) ⊔ View.copy u (pack Q d)) -
        M.center (shown S u (pack Q d)) =
      ((Cell.hull S ⊔ Cell.seg u).width - (Cell.hull S).width) * log 2 := by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat] using
    exact_hidden M S u (packed (Q := Q) hd)

include M in
/-- A real source, an actual residue at the destination, and strict
freshness in the closure under computation and interpolation. -/
theorem sourced {d : 𝓞 K} (hd : d ≠ 0)
    (gap : (Cell.hull S).width < (Cell.hull S ⊔ Cell.seg u).width) :
    let W := View.copies S (pack Q d)
    W.center.HoldsOn (Cell.hull S) (pack Q d) ∧
      ¬ (W ⊔ View.copy u (fun e => Q.res (pack Q d e))).center.Holds u (pack Q d) := by
  refine ⟨View.holdsOn_copies _ _,?_⟩
  simp only [residue]
  intro h
  have eq := sign_price (Q := Q) M S u hd
  rw [M.center_sup_copy (V := shown S u (pack Q d)) h,sub_self] at eq
  exact (mul_pos (sub_pos.mpr gap) (Real.log_pos (by norm_num : (1:ℝ) < 2))).ne eq

#print axioms exact_hidden
#print axioms sign_price
#print axioms sourced
end Orbit23
