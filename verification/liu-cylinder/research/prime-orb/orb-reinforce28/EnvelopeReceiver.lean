import BudgetReceiver
import EnvelopePayment

/-!
## Compare both receivers with one exponent and the same cutoff

Uses the supporting arithmetic of BridgeDigits and ChannelRange and the
OpenAI math library at revision 0a7d702ba75db81ba09de7600adeefcd637588c1
(Apache-2.0). The early and late price certificates are tied to the
same pair of half-channel suppliers by Channel.compact_labels.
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

namespace ByEnvelope
open OrbArithmetic.Sectors (tops high)
open PrimeOrb.Charge

def Pays (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ) (L : ℝ) : Prop :=
  ∀ k : ℕ, ∀ T : ℝ, T < k * log Q.q / 100 - L →
    ∀ᶠ s in Scale.large Q.q sa, Horizon.PriceTest Q s C (Thin.overhead Q k) T

lemma certificate {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (J : ColdPrice (ZMod Q.q)) (hPF : H.ProductFormulaAt i)
    (hred : IsReduction (H.global i) Q.res J)
    {C₀ : ℕ} {L : ℝ} {e : Scale Q.q sa → ℝ}
    (he₀ : Tendsto e (Scale.large Q.q sa) (𝓝 0))
    (h : Channel.Allows Q sa (H.restrict i) J C₀ (fun s => L + e s)) :
    Pays Q sa (C₀+1) L := by
  let C := C₀+1
  intro k T hT
  have highLim : Tendsto (fun s : Scale Q.q sa => (C:ℝ) * √(log s.m)) (Scale.large Q.q sa) atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp Scale.tendsto_m_real)).const_mul_atTop
      (by exact_mod_cast (show 0 < C from Nat.succ_pos _))
  have he := he₀.eventually
    (gt_mem_nhds (sub_pos.mpr hT))
  filter_upwards [h,Spectrum.room_eventually Q sa C,he,
    highLim.eventually (eventually_ge_atTop (Thin.overhead Q k))] with s late room err fit
  obtain ⟨n,hn,tests⟩ := late.exists
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨E,_,_,ι,_,V,a,y,ans,adm,small,hval,onto,lo⟩ :=
    tests C (Nat.le_succ _) k (fit.trans room) fit _ id
  have eq : tops Q s.m k y = ans := funext fun e => funext fun j => hval j e
  subst ans
  have price := lo _ id
  change Channel.price (id : (Fin n → ZMod (Q.q^k)) → _) n - (L + e s)
    ≤ jointGain (H.restrict i) J V a n (tops Q s.m k y) at price
  rw [ByBudget.value] at price
  refine ⟨_,inferInstance,inferInstance,H,i,J,hPF,hred,E,inferInstance,inferInstance,
    ι,inferInstance,n,inferInstance,V,a,y,adm,?_,_,tops Q s.m k y,
    fun _ _ e => funext fun j => congrArg (high Q s.m k) (e j),?_⟩
  · simpa only [Radix.limit_eq] using small
  · linarith only [price,err]


/-- There are two certified sufficient thresholds at one C. The later
scales can depend on the fixed slot count and the positive test margin.
The default cutoff is explicit. -/
theorem receiver (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ (C : ℕ) (M L : ℝ),
      L + 7 * log Q.q + 16000479999/100 + exp Q.q * log Q.q < M ∧
      first Q.q L + 700 + ⌊16000479999 / log Q.q⌋₊ + ⌊100*exp Q.q⌋₊ ≤ first Q.q M ∧
      Pays Q sa C M ∧ Pays Q sa C L := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  have hb : 1 ≤ (Q.q:ℝ) := by exact_mod_cast Q.q_one_lt.le
  have good := PrimeOrb.Envelope.good hb Q.c_pos
  obtain ⟨C₀,I,I',M,L,save,slots,old,h⟩ :=
    Channel.compact_labels Q hq sa (H.restrict i) J good
  refine ⟨C₀+1,M,L,save,slots,?_,certificate H i J hPF hred (Channel.transient Q sa I I') h⟩
  apply certificate H i J hPF hred (e := fun _ => 0) tendsto_const_nhds
  simpa only [add_zero] using old

/-- Both positive tests work eventually at the same scale. -/
theorem simultaneous (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ C m l : ℕ, l + 700 + ⌊16000479999 / log Q.q⌋₊ + ⌊100*exp Q.q⌋₊ ≤ m ∧
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ s in Scale.large Q.q sa,
      Horizon.PriceTest Q s C (Thin.overhead Q m) T ∧ Horizon.PriceTest Q s C (Thin.overhead Q l) T := by
  obtain ⟨C,M,L,_,save,old,h⟩ := receiver Q hq sa
  let m := first Q.q M
  let l := first Q.q L
  have h₁ := (fits Q.q_one_lt M m).mp le_rfl
  have h₂ := (fits Q.q_one_lt L l).mp le_rfl
  have pos := lt_min h₁ h₂
  have less := half_lt_self pos
  exact ⟨C,m,l,save,_,half_pos pos,
    (old m _ (less.trans_le (min_le_left _ _))).and (h l _ (less.trans_le (min_le_right _ _)))⟩

/-- With the same cutoff and the smaller comparison point. -/
theorem receiver_sharp (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ (C : ℕ) (M L : ℝ),
      L + 7 * log Q.q + 16000479999/100 + PrimeOrb.Envelope.gain Q.q * log Q.q < M ∧
      first Q.q L + 700 + ⌊16000479999 / log Q.q⌋₊ + ⌊100*PrimeOrb.Envelope.gain Q.q⌋₊ ≤ first Q.q M ∧
      Pays Q sa C M ∧ Pays Q sa C L := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  have hb : 1 ≤ (Q.q:ℝ) := by exact_mod_cast Q.q_one_lt.le
  have good := PrimeOrb.Envelope.good hb Q.c_pos
  obtain ⟨C₀,I,I',M,L,save,slots,old,h⟩ :=
    Channel.sharp_labels Q hq sa (H.restrict i) J good
  refine ⟨C₀+1,M,L,save,slots,?_,certificate H i J hPF hred (Channel.transient Q sa I I') h⟩
  apply certificate H i J hPF hred (e := fun _ => 0) tendsto_const_nhds
  simpa only [add_zero] using old

/-- Both positive tests work eventually at the same scale. -/
theorem simultaneous_sharp (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ C m l : ℕ, l + 700 + ⌊16000479999 / log Q.q⌋₊ + ⌊100*PrimeOrb.Envelope.gain Q.q⌋₊ ≤ m ∧
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ s in Scale.large Q.q sa,
      Horizon.PriceTest Q s C (Thin.overhead Q m) T ∧ Horizon.PriceTest Q s C (Thin.overhead Q l) T := by
  obtain ⟨C,M,L,_,save,old,h⟩ := receiver_sharp Q hq sa
  let m := first Q.q M
  let l := first Q.q L
  have h₁ := (fits Q.q_one_lt M m).mp le_rfl
  have h₂ := (fits Q.q_one_lt L l).mp le_rfl
  have pos := lt_min h₁ h₂
  have less := half_lt_self pos
  exact ⟨C,m,l,save,_,half_pos pos,
    (old m _ (less.trans_le (min_le_left _ _))).and (h l _ (less.trans_le (min_le_right _ _)))⟩

variable [IsGalois ℚ K]

theorem no_excess (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨C,M,L,_,_,_,h⟩ := receiver_sharp Q hq sa
  have pos := (fits Q.q_one_lt L (first Q.q L)).mp le_rfl
  exact PriceBridge.clash (half_pos pos) (h _ _ (half_lt_self pos))

theorem control : AxisSparse.Control := PriceBridge.to_control no_excess

theorem field (F : Type) [Field F] [NumberField F] :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH F :=
  FieldTarget.Recovery.strip control F

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  FieldTarget.Recovery.conclusion (FieldTarget.Recovery.line control)

#print axioms receiver_sharp
#print axioms simultaneous_sharp
#print axioms certificate
#print axioms simultaneous
#print axioms receiver
#print axioms no_excess
#print axioms control
#print axioms field
#print axioms statement
end ByEnvelope
end OrbArithmetic
