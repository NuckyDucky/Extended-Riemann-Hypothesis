import ChannelBinary

/-! ## The exact number of reports in characteristics 277 and 139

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

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Thin
open OrbArithmetic.Radix (limit limit_eq)
open OrbArithmetic.Sectors (high mirror flipLow)
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {slots m : ℕ}
  {l l' : ℝ} {proj : E → X} {next : F → E}
  {B U : View Plane X} {u v : X → Fin n → ZMod (Q.q^slots)}
open OrbArithmetic.Cylinders OrbArithmetic.Signed
open OrbArithmetic.Spectrum
open OrbArithmetic.Radix (seen tuple)
variable {bits d k : ℕ}

lemma count_by {T Y : Type} (f : T → X) (g : T → Y)
    (onto : Function.Surjective g) (e : ∀ x y, f x = f y ↔ g x = g y) :
    Nat.card (Set.range f) = Nat.card Y := by
  obtain ⟨rep,right⟩ := onto.hasRightInverse
  let b : Y → Set.range f := fun y => ⟨f (rep y),rep y,rfl⟩
  have bij : Function.Bijective b := by
    constructor
    · intro x y h
      have eq := (e (rep x) (rep y)).mp (congrArg Subtype.val h)
      rwa [right x,right y] at eq
    · rintro ⟨_,x,rfl⟩
      exact ⟨g x,Subtype.ext ((e _ _).mpr (right _))⟩
  exact Nat.card_congr (Equiv.ofBijective b bij).symm

variable (P R : Type) [Field P] [Field R] [IsAlgClosed P] [IsAlgClosed R]
  [CharP P 277] [CharP R 139]

theorem count_first (e : Packing d bits) (t : Choices d bits n) :
    Nat.card (Set.range (first P R e t)) = room d bits ^ n := by
  let g := fun (x : Words bits n) i => key e (x i)
  have surj : Function.Surjective g := (onto_key e).comp_left
  have eq : ∀ x y, first P R e t x = first P R e t y ↔ g x = g y :=
    fun x y => (same_report P R e t t x y).trans funext_iff.symm
  rw [count_by _ _ surj eq,Nat.card_eq_fintype_card,Fintype.card_fun,size,Fintype.card_fin]

theorem count_both (e : Packing d bits) (t : Choices d bits n) :
    Nat.card (Set.range (totals P R e t)) = (2^bits)^n := by
  rw [count_by (totals P R e t) id Function.surjective_id (fun _ _ => (Cylinders.injective P R e t).eq_iff)]
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card]

variable [NeZero n]
theorem first_price (e : Packing d bits) (t : Choices d bits n) :
    price (first P R e t) n = log (room d bits)/100 := by
  unfold price
  rw [count_first,Nat.cast_pow,log_pow,mul_div_cancel_left₀ _ (by exact_mod_cast (NeZero.pos n).ne' : (n:ℝ) ≠ 0)]

theorem both_price (e : Packing d bits) (t : Choices d bits n) :
    price (totals P R e t) n = bits * log 2 / 100 := by
  unfold price
  rw [count_both,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,
    mul_div_cancel_left₀ _ (by exact_mod_cast (NeZero.pos n).ne' : (n:ℝ) ≠ 0)]
  norm_num

#print axioms count_by
#print axioms count_first
#print axioms count_both
#print axioms first_price
#print axioms both_price
end OrbArithmetic.Channel
