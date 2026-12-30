import ChannelCeiling
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Charge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Reveal

/-! ## The saving when only a subset of residues occurs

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
open Activation.LowSensors
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A} {J : ColdPrice (ZMod Q.q)}
  [Finite E] [Nonempty E] [Fintype ι] {M B : ℝ}

theorem reduction {P : Pricing (𝓞 K) A} (red : IsReduction P Q.res J) (V : View Plane E) :
    J.center V ≤ P.price.center V := by
  have h := red V.center.layout (V.center.expand (1 : E → 𝓞 K))
  rw [← View.expand_hom,← View.expand_hom] at h
  rw [← WithBot.coe_le_coe,Price.coe_center,Price.coe_center]
  have h₁ : Q.res ∘ (1 : E → 𝓞 K) = 1 := funext fun _ => map_one Q.res
  have h₂ : P.map ∘ (1 : E → 𝓞 K) = 1 := funext fun _ => map_one P.map
  rw [h₁,h₂] at h
  exact h

def widthGain (t : Low Q E) := (t.cell ⊔ Cell.seg t.dest).width - t.cell.width

def actual (t : Low Q E) := widthGain t * log (Nat.card (Set.range t.res))

def saving (a : ι → Low Q E) := ∑ j, ((a j).charge - actual (a j))

omit [Finite E] in
lemma actual_le (t : Low Q E) : actual t ≤ t.charge := by
  rw [Low.charge_eq,mul_comm,actual,widthGain]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (Cell.width_mono le_sup_left))
  have hp : 0 < Nat.card (Set.range t.res) := Nat.card_pos
  apply log_le_log (by positivity)
  have ht := Nat.card_le_card_of_injective (Subtype.val : Set.range t.res → ZMod Q.q) Subtype.val_injective
  rw [Nat.card_zmod] at ht
  exact_mod_cast ht

omit [Finite E] in
lemma saving_nonneg (a : ι → Low Q E) : 0 ≤ saving a :=
  Finset.sum_nonneg fun j _ => sub_nonneg.mpr (actual_le (a j))

theorem low_geometry (J : ColdPrice (ZMod Q.q)) (held : ∀ j, V.center.HoldsOn (a j).cell (a j).res) :
    J.center (V.withLows a) ≤ J.center V + charge a - saving a := by
  let c : ∀ j, E → Set.range (a j).res := fun j => Set.rangeFactorization (a j).res
  have eq : ∀ j, View.copies {(a j).dest} (c j) = View.copy (a j).dest (a j).res := by
    intro j
    rw [View.copies_singleton]
    ext t x y
    rw [View.rel_copy,View.rel_copy]
    exact imp_congr_right fun _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have h := J.center_reveal_many V c (fun j => (a j).cell) (fun j => {(a j).dest})
    (fun j => (held j).of_fiber fun _ _ e => Subtype.ext e)
  simp only [eq,Cell.hull_singleton] at h
  rw [View.withLows,saving,Finset.sum_sub_distrib,charge]
  unfold actual widthGain
  linear_combination h

theorem improved {P : Pricing (𝓞 K) A} (red : IsReduction P Q.res J)
    (held : ∀ j, V.center.HoldsOn (a j).cell (a j).res) :
    J.center (V.withLows a) ≤ P.price.center V + charge a - saving a :=
  (low_geometry J held).trans (sub_le_sub (add_le_add (reduction red V) le_rfl) le_rfl)

#print axioms reduction
#print axioms actual_le
#print axioms saving_nonneg
#print axioms low_geometry
#print axioms improved
end OrbArithmetic.Channel
