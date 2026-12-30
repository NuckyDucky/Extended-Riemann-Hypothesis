import OrbAnySpan

/-!
## A uniform bound on the number of sustained deviations

The constants are chosen before the scale, the direction and the set
of centers. There is no lower cutoff on the positions of the windows.
-/
noncomputable section
namespace OrbArithmetic.Windows
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction
open private step from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
open private tlog eventually_log from OrbitSchedule
open private lo seed_pool from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge
def Rare (Q : DigitPrime K) (sa : ScaleParams) (F N : ℝ) : Prop :=
  ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ),
    ¬ Scattered s (Module.finrank ℚ K) (primeWeight g⁻¹) F N

/-- The receiver and price lower bound use exactly the same signed display. -/
theorem rare (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ F N : ℝ, 0 < F ∧ 0 < N ∧ Rare Q sa F N := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  obtain ⟨I,lower⟩ := Thin.fixed_expensive Q hq sa (H.restrict i) J
  obtain ⟨M,hM,b,_,large⟩ := lower 10
  let E := Thin.overhead Q (81*b)
  let N := need sa (Module.finrank ℚ K) E 0
  let F := E + reserve N 0
  have hE : 0 < E := Thin.overhead_pos _ _
  have hN : 0 < N := need_pos sa Module.finrank_pos hE.le le_rfl
  have hF : 0 < F := by unfold F; linarith only [hE,reserve_two hN.le (le_refl (0:ℝ))]
  refine ⟨F,N,hF,hN,?_⟩
  filter_upwards [large,scattered_install Q sa (I+3) 0] with s hs hu
  obtain ⟨L,_,_,ι,_,n,_,V,a,y,adm,narrow,_,expensive⟩ := hs
  intro g hot
  obtain ⟨w⟩ := hu g (signed_core Q hq s g⁻¹) E 0 hE.le le_rfl hot H i hPF adm narrow 1 le_rfl
  let p := Thin.fixed (81*b) M hM
  let e := Signed.pack 3 p.bits
  have hc := w.joint hred (Signed.report e ∘ Thin.words p Q s.m y)
    (fun _ _ h => congrArg (Signed.report e)
      (funext fun j => congrArg (Thin.word p Q s.m) (h j)))
  exact (under_ten s).not_ge ((expensive e).trans hc)

omit [IsGalois ℚ K] in
theorem Rare.card {F N : ℝ} (hr : Rare Q sa F N) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ∀ Z : Finset ℝ,
    (∀ z ∈ Z, Hot s (Module.finrank ℚ K) (primeWeight g⁻¹) F z) →
    (∀ z ∈ Z, ∀ y ∈ Z, z ≠ y → 2*(radius sa).inner ≤ |z-y|) → (Z.card:ℝ) < N := by
  filter_upwards [hr] with s hs g Z hot apart
  exact lt_of_not_ge fun hn => hs g ⟨Z,hn,hot,apart⟩

#print axioms rare
#print axioms Rare.card
end OrbArithmetic.Windows
