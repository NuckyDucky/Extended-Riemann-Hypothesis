import WidthLocalPanel

/-! ## Pay a single fee for all centers above the cutoff

Adapts OpenAI math Activation/Gain/Global, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Localized
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open Activation Activation.Gain
open scoped Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Simultaneous

variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {peak ε : ℝ} {d u : T.I → ℝ}
variable {cut R : ℝ}
attribute [local instance] Panel.fin

open private price_fee tendsto_price fee fee_zero from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula

omit [NumberField K] in
lemma charge_tail [Mask.Law] [Finite L] [Nonempty L]
    {A : Type} [Field A] (S T : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A)
    (left right : T.I → Tent) {p : ℝ} (hp : 0 ≤ p) (hc : 0 < cut)
    (loss : ∀ j x, (left j).W x ≤ max ((right j).W x) 0 + (if cut/2 < x then p else 0)) :
    (S ++ {T with tent := left}).bar V P ≤
      (S ++ {T with tent := right}).bar V P + ∑ _ : T.I, p/(cut/2) := by
  let U := {T with tent := right}
  let W := {T with tent := left}
  apply le_of_tendsto_of_tendsto (tendsto_price ..) ((tendsto_price ..).add_const _)
  filter_upwards [barFilter_pos] with b hb
  refine le_trans (price_fee (S ++ W) (S ++ U) V P hb
    (Sum.elim (fun _ => 0) (fun _ => p)) (Sum.elim (fun _ => 1) (fun _ => cut/2))
    (Sum.rec (fun _ => le_rfl) (fun _ => hp))
    (Sum.rec (fun _ => zero_lt_one) (fun _ => half_pos hc)) ?_) ?_
  · rintro (i|l)
    · refine .inr ⟨_,(S.has i).inl U,fun y => ?_⟩
      simp only [Sum.elim_inl,fee_zero,add_zero]
      exact le_max_left ..
    · exact .inr ⟨_,(U.has l).inr S,loss l⟩
  · rw [Sensors.sum_append]
    simp only [Sum.elim_inl,Sum.elim_inr,zero_div,Finset.sum_const_zero,zero_add]
    exact le_rfl

#print axioms charge_tail
end OrbArithmetic.Localized
