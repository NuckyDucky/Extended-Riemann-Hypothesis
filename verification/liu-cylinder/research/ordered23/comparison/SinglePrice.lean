import RootedComparison
import AxisMirror
import Margin
/- Specialization of FieldTarget.AxisCollision.wins (RootedComparison).
   The price is supplied at just one embedding. The digit construction uses
   OpenAI math Resonance and Comparison, Apache-2.0, 0a7d702b. -/
import Fine
import AxisLayerDensity
import CylinderCeiling
import MultiGrid
import RecoveredView
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField

open AxisBarrier
attribute [local instance] readKnowledge

def OnePrice : Prop :=
  ∃ (A : Type) (_ : Field A) (_ : IsAlgClosed A) (H : ColdPrice A)
    (i : K →+* A), H.ProductFormulaAt i

theorem necessary {Q : DigitPrime K} {P : ScaleParams} {C : ℕ}
    {s : Scale Q.q P} {η : ℝ} (h : Above Q C s η) : OnePrice := by
  obtain ⟨A,a,b,H,i,_,hf,_⟩ := h
  exact ⟨A,a,b,H,i,hf⟩

theorem raw_supply (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (P : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    UnboundedGain Q P H J := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  obtain ⟨C,blocks⟩ := OrbitContext.from_circuits
    (AxisResonance.digit AxisMirror.mirror Q hq P H J)
  refine ⟨C,fun R => ?_⟩
  filter_upwards [blocks R] with s hs
  obtain ⟨f,E,_,_,ι,_,n,_,V,a,y,w,b⟩ := hs
  obtain ⟨W,ad,price⟩ := b.realize
  exact ⟨_,inferInstance,inferInstance,ι,inferInstance,n,inferInstance,W,_,_,ad,price⟩

theorem single_price (h : OnePrice) (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (P : ScaleParams) :
    ∃ C : ℕ, ∀ η : ℝ, ∀ᶠ s in Scale.large Q.q P, Above Q C s η := by
  obtain ⟨A,a,b,H,i,hf⟩ := h
  obtain ⟨J,hJ⟩ := hf.exists_reduction Q.res (ZMod.ringHom_surjective Q.res)
  obtain ⟨C,win⟩ := raw_supply Q hq P (H.restrict i) J
  refine ⟨C,fun η => ?_⟩
  filter_upwards [win η] with s hs
  exact ⟨A,a,b,H,i,J,hf,hJ,hs⟩

theorem single_excludes (h : OnePrice) (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (P : ScaleParams) : ∀ᶠ s in Scale.large Q.q P,
    ¬ BandExcess s.b s.m Q.q s.H s.core 6 (derivedAverage K) := by
  obtain ⟨C,hc⟩ := single_price h Q hq P
  filter_upwards [hc 1, excludes Q P C zero_lt_one] with s hw no
  exact no hw

#print axioms raw_supply
#print axioms single_price
#print axioms necessary
#print axioms single_excludes
end Orbit23
