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

/-- A positive margin for one admissible input, with prices allowed to depend on s. -/
def Above (Q : DigitPrime K) {P : ScaleParams} (C : ℕ) (s : Scale Q.q P) (η : ℝ) : Prop :=
  ∃ (A : Type) (_ : Field A) (_ : IsAlgClosed A) (H : ColdPrice A) (i : K →+* A)
    (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧
    Extraction.IsReduction (H.global i) Q.res J ∧
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (n : ℕ) (_ : NeZero n) (V : View Plane E) (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Admissible Q s C V lows y ∧ η ≤ gain (H.restrict i) J V lows y

theorem excludes (Q : DigitPrime K) (P : ScaleParams) (C : ℕ) {η : ℝ} (hp : 0 < η) :
    ∀ᶠ s in Scale.large Q.q P, Above Q C s η →
      ¬ BandExcess s.b s.m Q.q s.H s.core 6 (derivedAverage K) := by
  filter_upwards [vanishing_upper Q P C (half_pos hp)] with s h
  rintro ⟨A,_,_,H,i,J,pf,red,L,_,_,ι,_,n,_,V,lows,y,adm,high⟩ ex
  exact (half_lt_self hp).not_ge (high.trans (h ex H i pf J red adm))

#print axioms excludes
end Orbit23
