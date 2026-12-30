import PulseReceiver

/-!
## One physical receiver fits a whole ray of width allowances

The sample, sensors, answer, and gain are chosen before the allowance.
Widening a ceiling does not extract additional high digits.
The signature follows HorizonChosen and the pinned OpenAI math notation
(0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Horizon
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

def SameSample (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ) (E T : ℝ) : Prop :=
  ∃ (A : Type) (_ : Field A) (_ : IsAlgClosed A) (H : ColdPrice A) (i : K →+* A)
    (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧ IsReduction (H.global i) Q.res J ∧
    ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (ι : Type) (_ : Fintype ι)
      (n : ℕ) (_ : NeZero n) (V : View Plane L) (a : ι → Low Q L) (y : Fin n → L → 𝓞 K),
      Admissible Q s C V a y ∧
      ∃ (β : Type) (f : L → β), (∀ l l', (∀ j, y j l = y j l') → f l = f l') ∧
        T ≤ jointGain (H.restrict i) J V a n f ∧
        ∀ E' : ℝ, E ≤ E' → ∀ j l, WidthLE (y j l) (s.m * Q.c + E')

variable {s : Scale Q.q sa} {C : ℕ} {E E' T T' : ℝ}

theorem PriceTest.freeze (h : PriceTest Q s C E T) : SameSample Q s C E T := by
  obtain ⟨A,hA,hc,H,i,J,p,r,L,hf,hn,ι,hi,n,h0,V,a,y,g,w,β,f,obs,t⟩ := h
  exact ⟨A,hA,hc,H,i,J,p,r,L,hf,hn,ι,hi,n,h0,V,a,y,g,β,f,obs,t,
    fun _ he j l => (w j l).mono (add_le_add le_rfl he)⟩

theorem SameSample.test (h : SameSample Q s C E T) (he : E ≤ E') (ht : T' ≤ T) :
    PriceTest Q s C E' T' := by
  obtain ⟨A,hA,hc,H,i,J,p,r,L,hf,hn,ι,hi,n,h0,V,a,y,g,β,f,obs,t,w⟩ := h
  exact ⟨A,hA,hc,H,i,J,p,r,L,hf,hn,ι,hi,n,h0,V,a,y,g,w _ he,β,f,obs,ht.trans t⟩

theorem same_iff : SameSample Q s C E T ↔ PriceTest Q s C E T :=
  ⟨fun h => h.test le_rfl le_rfl,PriceTest.freeze⟩

theorem at_digits {u v : ℕ} (h : SameSample Q s C (Thin.overhead Q u) T) (hu : u ≤ v) :
    PriceTest Q s C (Thin.overhead Q v) T := by
  refine h.test ?_ le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) Q.c_pos.le) le_rfl

#print axioms same_iff
#print axioms at_digits
end OrbArithmetic.Horizon

namespace OrbArithmetic.ByPulse
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.Pulse (copies)
variable {K : Type} [Field K] [NumberField K]

theorem frozen (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ C m v l : ℕ, l + 200 * copies Q.q ≤ v ∧
    v + 700 + ⌊16000479999 / log Q.q⌋₊ ≤ m ∧
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ s in Scale.large Q.q sa,
      Horizon.SameSample Q s C (Thin.overhead Q l) T := by
  obtain ⟨C,m,v,l,a,b,T,p,h⟩ := simultaneous Q hq sa
  exact ⟨C,m,v,l,a,b,T,p,h.mono fun _ z => z.2.2.freeze⟩

#print axioms frozen
end OrbArithmetic.ByPulse
