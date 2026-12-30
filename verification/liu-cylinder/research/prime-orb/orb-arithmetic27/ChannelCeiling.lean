import ChannelLow
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Kernels
import WidthPrice

/-! ## A finite ceiling for any report at the final site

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

open OrbArithmetic.Cylinders
open OrbArithmetic.Radix (seen)
variable {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A} {J : ColdPrice (ZMod Q.q)}
  [Finite E] [Nonempty E] [Fintype ι] {M B : ℝ}

def price {T : Type} (f : T → X) (n : ℕ) := log (Nat.card (Set.range f)) / n / 100

omit [Nonempty E] in
lemma copy_bound {T : Type} [Finite T] [Nonempty T] (f : T → X) (z : E → T) :
    J.center (V ⊔ View.copy finalSite (f ∘ z)) ≤ J.center V + log (Nat.card (Set.range f))/100 := by
  let g : E → Set.range f := fun e => ⟨f (z e),z e,rfl⟩
  have eq : View.copy finalSite (f ∘ z) = View.copy finalSite g := by
    ext t x y
    rw [View.rel_copy,View.rel_copy]
    exact imp_congr_right fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [eq]
  refine (J.center_sup_le ..).trans (add_le_add le_rfl ?_)
  apply (J.center_comap_le (View.atom finalSite (Set.range f)) g).trans
  rw [Price.center_atom,finalSite,norm_smul,norm_axis]
  norm_num
  exact le_of_eq (by ring)

theorem ceiling {T : Type} [Finite T] [Nonempty T]
    (red : IsReduction (H.global i) Q.res J) (low : LowOK V n a M B) (f : T → X) (z : E → T) :
    jointGain (H.restrict i) J V a n (f ∘ z) ≤ price f n := by
  have c := copy_bound (J:=J) (V:=V.withLows a) f z
  have b := base red low
  unfold jointGain price
  rw [div_right_comm (log _) (n:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linear_combination c + b

theorem seen_le {bits slots m : ℕ} (red : IsReduction (H.global i) Q.res J)
    (low : LowOK V n a M B) (y : Fin n → E → 𝓞 K) (f : Words bits n → X) :
    seen Q m slots bits (H.restrict i) J V a y f ≤ price f n :=
  ceiling red low f _

#print axioms copy_bound
#print axioms ceiling
#print axioms seen_le
end OrbArithmetic.Channel
