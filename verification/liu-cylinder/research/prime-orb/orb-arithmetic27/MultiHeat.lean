import MultiFee
import MultiPanel

/-! ## The same lowered family may be used in the finite place comparison

Adapts OpenAI math Activation/Gain/Final, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Simultaneous
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open Activation Activation.Gain
open scoped Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {peak ε : ℝ} {d u : T.I → ℝ}
open private price_mono from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula

def Supported (Y T : Sensors (𝓞 K) L) : Prop :=
  ∀ j, (∀ z, (Y.tent j).W z ≤ 0) ∨ ∃ k : T.I, T.z k = Y.z j ∧
    ∀ z, (Y.tent j).W z ≤ max ((T.tent k).W z) 0

variable {Y : Sensors (𝓞 K) L}
variable [Sensors.Law] [Mask.Law] [Finite L] [Nonempty L] {A : Type} [Field A] [IsAlgClosed A]
    {H : ColdPrice A} {i : K →+* A}

theorem thermal (heat : Thermal) (hy : Supported Y T)
    {goal : T.I → ℝ} (f : Panel (S ++ Y) T V d peak goal ε)
    {θ φ : f.Knob → ℝ} (hθ : θ ∈ f.region) (hφ : φ ∈ f.region)
    (v : FinPlace K) {c : ℝ} (hc : 0 < c) (step : φ = θ - c • f.dir v) :
    ∀ δ > 0, ∀ᶠ t in barFilter, ∀ (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
      (S ++ {T with tent := f.tent θ}).price V (p.pricing ht) t ≤
        (S ++ {T with tent := f.tent φ}).bar V (H.global i) + δ := by
  intro δ hδ
  let plus := {T with tent := f.tent θ}
  let minus := {T with tent := f.tent φ}
  have cold : ((S ++ Y) ++ minus).bar V (H.global i) ≤
      (S ++ minus).bar V (H.global i) := by
    apply Sensors.Law.mono
    rintro ((j|j)|j)
    · exact .inr ⟨_,(S.has j).inl minus,fun _ => le_max_left ..⟩
    · rcases hy j with e | ⟨k,eq,hk⟩
      · exact .inl e
      right
      change ∃ t, (S ++ minus).Has (Y.z j) t ∧ _
      rw [← eq]
      refine ⟨_,(minus.has k).inr S,fun x => (hk x).trans ?_⟩
      by_cases ha : 0 < (T.tent k).W x
      · exact max_le_max (f.anchor hφ k x ha) le_rfl
      · exact max_le (le_max_of_le_right (not_lt.mp ha)) (le_max_right ..)
    · exact .inr ⟨_,(minus.has j).inr S,fun _ => le_max_left ..⟩
  have offer := heat H i V (S ++ Y) plus (f.tent φ) v hc (f.cover hθ hφ v c step) δ hδ
  filter_upwards [barFilter_pos,offer] with t ht h p hp
  refine (le_trans ?_ (h p hp)).trans (add_le_add cold le_rfl)
  apply price_mono V (p.pricing hp) ht
  rintro (j|j)
  · exact .inr ⟨_,((S.has j).inl Y).inl plus,fun _ => le_max_left ..⟩
  · exact .inr ⟨_,(plus.has j).inr (S ++ Y),fun _ => le_max_left ..⟩

#print axioms thermal
end OrbArithmetic.Simultaneous
