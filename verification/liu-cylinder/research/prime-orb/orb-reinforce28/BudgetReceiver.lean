import BudgetLabels
import BridgeFirst

/-!
## The digit receiver with an explicit comparison of costs

Uses the supporting arithmetic of BridgeDigits and ChannelRange and the
OpenAI math library at revision 0a7d702ba75db81ba09de7600adeefcd637588c1
(Apache-2.0). The early and late price certificates are tied to the
same pair of half-channel suppliers by Channel.paired_labels.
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
namespace Channel

lemma transient (Q : DigitPrime K) (sa : ScaleParams) (I I' : ℕ) :
    Tendsto (remainder Q I I') (Scale.large Q.q sa) (𝓝 0) := by
  have hn : Tendsto (fun s : Scale Q.q sa => (s.N : ℝ)) (Scale.large Q.q sa) atTop :=
    tendsto_atTop_mono (fun s => by exact_mod_cast s.m_le_N) Scale.tendsto_m_real
  have hb : Tendsto (fun s : Scale Q.q sa => ((s.b : ℝ)^2)⁻¹)
      (Scale.large Q.q sa) (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Scale.tendsto_b_real).inv_tendsto_atTop
  have hd : Tendsto (fun s : Scale Q.q sa => startDebit Q s) (Scale.large Q.q sa) (𝓝 0) := by
    have eq : (fun s : Scale Q.q sa => startDebit Q s) =
        fun s => ((s.b : ℝ)^2)⁻¹ * log Q.q := by
      funext s
      have hm : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
      have hh : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
      rw [startDebit,Scale.N,Nat.cast_mul,Nat.cast_pow]
      field_simp
    rw [eq]
    simpa using hb.mul_const (log Q.q)
  have ht (D : ℕ) :
      Tendsto (fun s : Scale Q.q sa => temporary Q s D) (Scale.large Q.q sa) (𝓝 0) := by
    unfold temporary
    simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero,zero_mul,zero_add] using
      (((hn.inv_tendsto_atTop.const_mul 4).mul_const (DigitSum.penalty Q D)).add hd)
  have he := ((ht I).add (ht I')).add hd
  simp only [zero_add] at he
  exact he
end Channel

namespace ByBudget
open OrbArithmetic.Sectors (tops high)
open PrimeOrb.Charge

/-- A pure cardinality result on the actual digit type. -/
theorem value (Q : DigitPrime K) (k n : ℕ) [NeZero n] :
    Channel.price (id : (Fin n → ZMod (Q.q^k)) → _) n = k * log Q.q / 100 := by
  have : NeZero Q.q := ⟨Q.prime_q.ne_zero⟩
  exact digits Q.q k n

theorem receiver (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ (C : ℕ) (M L : ℝ),
      L + 7 * log Q.q + 16000479999/100 < M ∧
      first Q.q L + 700 + ⌊16000479999 / log Q.q⌋₊ ≤ first Q.q M ∧
      ∀ k : ℕ, ∀ T : ℝ, T < k * log Q.q / 100 - L →
        ∀ᶠ s in Scale.large Q.q sa, Horizon.PriceTest Q s C (Thin.overhead Q k) T := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  obtain ⟨C₀,I,I',M,L,save,slots,_,h⟩ := Channel.paired_labels Q hq sa (H.restrict i) J
  let C := C₀+1
  refine ⟨C,M,L,save,slots,fun k T hT => ?_⟩
  have highLim : Tendsto (fun s : Scale Q.q sa => (C:ℝ) * √(log s.m)) (Scale.large Q.q sa) atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp Scale.tendsto_m_real)).const_mul_atTop
      (by exact_mod_cast (show 0 < C from Nat.succ_pos _))
  have he := (Channel.transient Q sa I I').eventually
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
  change Channel.price (id : (Fin n → ZMod (Q.q^k)) → _) n - (L + Channel.remainder Q I I' s)
    ≤ jointGain (H.restrict i) J V a n (tops Q s.m k y) at price
  rw [value] at price
  refine ⟨_,inferInstance,inferInstance,H,i,J,hPF,hred,E,inferInstance,inferInstance,
    ι,inferInstance,n,inferInstance,V,a,y,adm,?_,_,tops Q s.m k y,
    fun _ _ e => funext fun j => congrArg (high Q s.m k) (e j),?_⟩
  · simpa only [Radix.limit_eq] using small
  · linarith only [price,err]

variable [IsGalois ℚ K]

theorem no_excess (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨C,M,L,_,_,h⟩ := receiver Q hq sa
  have pos := (fits Q.q_one_lt L (first Q.q L)).mp le_rfl
  exact PriceBridge.clash (half_pos pos) (h _ _ (half_lt_self pos))

theorem control : AxisSparse.Control := PriceBridge.to_control no_excess

theorem field (F : Type) [Field F] [NumberField F] :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH F :=
  FieldTarget.Recovery.strip control F

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  FieldTarget.Recovery.conclusion (FieldTarget.Recovery.line control)

#print axioms Channel.transient
#print axioms value
#print axioms receiver
#print axioms no_excess
#print axioms control
#print axioms field
#print axioms statement
end ByBudget
end OrbArithmetic
