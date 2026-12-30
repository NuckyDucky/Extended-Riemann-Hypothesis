import WidthPeaks
import WidthRange
import OrbApplication

/-! ## Both sides of the price of a single-position read

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open scoped Classical
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

open OrbArithmetic.Cylinders OrbArithmetic.Points OrbArithmetic.Sampling
open Signed Activation Activation.Extraction
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
  {Q : DigitPrime K} {s : Scale Q.q sa}
  {A : Type} [Field A] {H : ColdPrice A} {i : K →+* A} {J : ColdPrice (ZMod Q.q)}
  {E ι X : Type} [Finite E] [Nonempty E] [Fintype ι]
  {n slots bits C j : ℕ} [NeZero n] {x loss : ℝ}
  {V : View Plane E} {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

theorem receiver_rate (hred : IsReduction (H.global i) Q.res J)
    {g : Gal(K/ℚ)} {h τ B : ℝ} (w : Receiver Q H i V a y g h τ B)
    (s : Scale Q.q sa) (slots : ℕ) (f : Words bits n → X) :
    seen Q s.m slots bits (H.restrict i) J V a y f ≤ B + (1/50)*exp (-τ) :=
  w.joint hred (f ∘ tuple (fixed bits 0 le_rfl) slots Q s.m y)
    (fun _ _ e => congrArg f (funext fun k =>
      congrArg (decode (fixed bits 0 le_rfl) slots Q s.m) (e k)))

attribute [local instance] Cylinders.p277 Cylinders.p139

def Demand (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice A) (i : K →+* A)
    (J : ColdPrice (ZMod Q.q)) (C : ℕ) (x loss T : ℝ) : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (E : Type) (_ : Finite E) (_ : Nonempty E)
    (ι : Type) (_ : Fintype ι) (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
    Full Q s (H.restrict i) J C (places Q x) (capacityBits Q x) loss n V a y ∧
    (∀ k l, WidthLE (y k l) (s.m * Q.c + x)) ∧
    Rates Q s (H.restrict i) J 1 x loss V a y ∧
    (T < seen Q s.m (places Q x) (capacityBits Q x) (H.restrict i) J V a y
      (first A277 A139 (Signed.pack 3 _) (fun _ _ _ => Cylinders.ordinary 3))) ∧
    (∀ g : Gal(K/ℚ), ∀ t : ℝ, 1 ≤ t → ∃ h : ℝ,
      Nonempty (Receiver Q H i V a y g h t (Width.price s (Module.finrank ℚ K) 1 x 0 t))) ∧
    (∀ (g : Gal(K/ℚ)) (h τ B : ℝ), Receiver Q H i V a y g h τ B →
      Radix.slope * amount Q x - loss < B + (1/50)*exp (-τ) ∧ T < B + (1/50)*exp (-τ))

theorem demand [IsGalois ℚ K] [IsAlgClosed A] (hPF : H.ProductFormulaAt i)
    (hred : IsReduction (H.global i) Q.res J) (ok : Points.Ready Q (C+1) s)
    {T : ℝ} (hi : T ≤ Radix.slope * (74/81) * amount Q x - loss)
    (hx : 0 ≤ x) (full : Full Q s (H.restrict i) J C (places Q x) (capacityBits Q x) loss n V a y)
    (narrow : ∀ k l, WidthLE (y k l) (s.m * Q.c + x))
    (r : Rates Q s (H.restrict i) J 1 x loss V a y) :
    Demand Q s H i J C x loss T := by
  let p := Signed.pack 3 (capacityBits Q x)
  let t : Choices 3 (capacityBits Q x) n := fun _ _ _ => Cylinders.ordinary 3
  obtain ⟨_,_,pair,one,_,_⟩ := r A277 A139 p t
  have e := hi.trans_lt one
  refine ⟨n,inferInstance,E,inferInstance,inferInstance,ι,inferInstance,
    V,a,y,full,narrow,r,e,?_,?_⟩
  · exact fun g u hu => ⟨_,Width.receiver ok g hx hPF full.sample.adm narrow u hu⟩
  · intro g h τ B w
    exact ⟨pair.trans_le (receiver_rate hred w s _ (totals A277 A139 p t)),
      e.trans_le (receiver_rate hred w s _ (first A277 A139 p t))⟩

#print axioms receiver_rate
#print axioms demand
end OrbArithmetic.Spectrum
