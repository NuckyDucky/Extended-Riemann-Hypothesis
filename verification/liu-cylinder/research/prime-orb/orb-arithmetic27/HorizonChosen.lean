import HorizonTest
import ArcTest
import OrbApplication

/-! ## Arbitrarily expensive first readings at a fixed width overhead

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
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

open OrbArithmetic.Cylinders (A277)
attribute [local instance] Cylinders.p277

def PriceTest (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ) (E T : ℝ) : Prop :=
  ∃ (A : Type) (_ : Field A) (_ : IsAlgClosed A) (H : ColdPrice A) (i : K →+* A)
    (J : ColdPrice (ZMod Q.q)), H.ProductFormulaAt i ∧ IsReduction (H.global i) Q.res J ∧
    ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (ι : Type) (_ : Fintype ι)
      (n : ℕ) (_ : NeZero n) (V : View Plane L) (a : ι → Low Q L) (y : Fin n → L → 𝓞 K),
      Admissible Q s C V a y ∧
      (∀ j l, WidthLE (y j l) (s.m * Q.c + E)) ∧
      ∃ (β : Type) (f : L → β), (∀ l l', (∀ j, y j l = y j l') → f l = f l') ∧
        T ≤ jointGain (H.restrict i) J V a n f

theorem choose (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ C : ℕ, ∀ d : ℕ, ∀ T : ℝ, ∃ b : ℕ, 0 < b ∧
      ∀ᶠ z in Varying.horizon Q.q, PriceTest Q z.2 C (Thin.overhead Q (3^(d+1)*b)) T := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  obtain ⟨C,h⟩ := test Q hq (H.restrict i) J
  refine ⟨C,fun d T => ?_⟩
  obtain ⟨b,hb,late⟩ := h d T
  refine ⟨b,hb,?_⟩
  filter_upwards [late] with z trials
  obtain ⟨n,hn,L,_,_,ι,_,V,a,y,adm,narrow,_,expensive⟩ := trials.exists
  have : NeZero n := ⟨hn.ne'⟩
  let k := 3^(d+1)*b
  let p := Thin.fixed k 0 le_rfl
  let e := Signed.pack d k
  let t : Single.Picks d k n := fun _ _ _ => Single.base d
  exact ⟨_,inferInstance,inferInstance,H,i,J,hPF,hred,L,inferInstance,inferInstance,
    ι,inferInstance,n,inferInstance,V,a,y,adm,narrow,_,
    Single.first A277 e t ∘ Radix.tuple p k Q z.2.m y,
    fun _ _ h => congrArg (Single.first A277 e t)
      (funext fun j => congrArg (Radix.decode p k Q z.2.m) (h j)),expensive A277 e t⟩

/-- Repetitions of the three-sign 277 block suffice. -/
theorem fixed (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (C : ℕ) (E : ℝ), 0 < E ∧ ∀ᶠ z in Varying.horizon Q.q, TestAt Q z.2 C E := by
  obtain ⟨C,h⟩ := choose Q hq
  obtain ⟨b,_,late⟩ := h 0 10
  exact ⟨C,_,Thin.overhead_pos _ _,late⟩

#print axioms choose
#print axioms fixed
end OrbArithmetic.Horizon
