import EnvelopeReceiver
import PulsePayment

/-! ## Three prices for one choice of digit data

The two exact prices have the same finite-scale remainder. All three
tests use a common strictly positive margin on the same late scales.
The witnesses to the tests need not coincide.
-/
noncomputable section
namespace OrbArithmetic
open Filter Real NumberField FieldTarget FieldTarget.PrimePairs
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open OrbArithmetic.Points
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
  {sa : ScaleParams}

namespace ByPulse
open PrimeOrb.Charge
open PrimeOrb.Pulse (copies)
open OrbArithmetic.ByEnvelope (Pays certificate)

theorem receiver (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ (C : ℕ) (M V L : ℝ),
      V + 7 * log Q.q + 16000479999/100 < M ∧
      L + 2 * (copies Q.q:ℝ) * log Q.q ≤ V ∧
      first Q.q V + 700 + ⌊16000479999 / log Q.q⌋₊ ≤ first Q.q M ∧
      first Q.q L + 200 * copies Q.q ≤ first Q.q V ∧
      Pays Q sa C M ∧ Pays Q sa C V ∧ Pays Q sa C L := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  have hb : 1 ≤ (Q.q:ℝ) := by exact_mod_cast Q.q_one_lt.le
  have good := PrimeOrb.Envelope.good hb Q.c_pos
  obtain ⟨C₀,I,I',M,V,L,p,w,b,c,o,g,h⟩ :=
    Channel.actual_loss Q hq sa (H.restrict i) J good
  have e := Channel.transient Q sa I I'
  refine ⟨C₀+1,M,V,L,p,w,b,c,?_,certificate H i J hPF hred e g,
    certificate H i J hPF hred e h⟩
  apply certificate H i J hPF hred (e := fun _ => 0) tendsto_const_nhds
  simpa only [add_zero] using o

theorem simultaneous (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ C m v l : ℕ, l + 200 * copies Q.q ≤ v ∧
    v + 700 + ⌊16000479999 / log Q.q⌋₊ ≤ m ∧
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ s in Scale.large Q.q sa,
      Horizon.PriceTest Q s C (Thin.overhead Q m) T ∧
      Horizon.PriceTest Q s C (Thin.overhead Q v) T ∧
      Horizon.PriceTest Q s C (Thin.overhead Q l) T := by
  obtain ⟨C,M,V,L,_,_,a,b,old,mid,h⟩ := receiver Q hq sa
  let m := first Q.q M
  let v := first Q.q V
  let l := first Q.q L
  have h₁ := (fits Q.q_one_lt M m).mp le_rfl
  have h₂ := (fits Q.q_one_lt V v).mp le_rfl
  have h₃ := (fits Q.q_one_lt L l).mp le_rfl
  have pos := lt_min h₁ (lt_min h₂ h₃)
  have x := half_lt_self pos
  have y := x.trans_le (min_le_right _ _)
  exact ⟨C,m,v,l,b,a,_,half_pos pos,
    (old m _ (x.trans_le (min_le_left _ _))).and
    ((mid v _ (y.trans_le (min_le_left _ _))).and (h l _ (y.trans_le (min_le_right _ _))))⟩

variable [IsGalois ℚ K]

theorem no_excess (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨C,m,v,l,_,_,T,pos,h⟩ := simultaneous Q hq sa
  exact PriceBridge.clash pos (h.mono fun _ t => t.2.2)

theorem control : AxisSparse.Control := PriceBridge.to_control no_excess

theorem field (F : Type) [Field F] [NumberField F] :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH F :=
  FieldTarget.Recovery.strip control F

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  FieldTarget.Recovery.conclusion (FieldTarget.Recovery.line control)

#print axioms simultaneous
#print axioms receiver
#print axioms no_excess
#print axioms control
#print axioms field
#print axioms statement
end ByPulse
end OrbArithmetic
