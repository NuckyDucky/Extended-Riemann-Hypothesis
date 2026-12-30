import BridgeFirst
import ChannelRange

/-! ## Two suppliers for the same price test

This supported layer uses the OpenAI math library at revision
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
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

namespace ByDigits
open OrbArithmetic.Sectors (tops high)

/-- The first nonnegative number of slots whose gain bound is strictly positive. -/
def slots (q : ℕ) (loss : ℝ) : ℕ :=
  if loss < 0 then 0 else ⌊loss * 100 / log q⌋₊ + 1

theorem slots_iff {q : ℕ} (hq : 1 < q) (loss : ℝ) (k : ℕ) :
    slots q loss ≤ k ↔ 0 < k * log q / 100 - loss := by
  have h : 0 < log q := log_pos (by exact_mod_cast hq)
  unfold slots
  split
  · rename_i hl
    exact iff_of_true (Nat.zero_le _) (sub_pos.mpr (hl.trans_le (by positivity)))
  · rename_i hl
    rw [sub_pos, lt_div_iff₀ (by norm_num : (0:ℝ) < 100),
        ← div_lt_iff₀ h, Nat.succ_le_iff, Nat.floor_lt (div_nonneg
          (mul_nonneg (le_of_not_gt hl) (by norm_num)) h.le)]

theorem value (Q : DigitPrime K) (k n : ℕ) [NeZero n] :
    Channel.price (id : (Fin n → ZMod (Q.q^k)) → _) n = k * log Q.q / 100 := by
  have : NeZero Q.q := ⟨Q.prime_q.ne_zero⟩
  unfold Channel.price
  rw [Set.range_id,Nat.card_univ,Nat.card_eq_fintype_card,Fintype.card_fun,
      Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,
      mul_div_cancel_left₀ _ (by exact_mod_cast (NeZero.pos n).ne' : (n:ℝ) ≠ 0)]

/-- No sign encoding is used. A fixed digit length, selected after the loss
and before the scale and the lane count, gives the common price test. -/
theorem supply (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∃ (C : ℕ) (loss : ℝ), ∀ k : ℕ, ∀ᶠ s in Scale.large Q.q sa,
      Horizon.PriceTest Q s C (Thin.overhead Q k) (k * log Q.q / 100 - loss) := by
  obtain ⟨H,i,J,hPF,hred⟩ := price_pair Q
  obtain ⟨C₀,loss,h⟩ := Channel.lower Q hq sa (H.restrict i) J
  let C := C₀+1
  refine ⟨C,loss,fun k => ?_⟩
  have highLim : Tendsto (fun s : Scale Q.q sa => (C:ℝ) * √(log s.m)) (Scale.large Q.q sa) atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp Scale.tendsto_m_real)).const_mul_atTop
      (by exact_mod_cast (show 0 < C from Nat.succ_pos _))
  filter_upwards [h C (Nat.le_succ _),highLim.eventually (eventually_ge_atTop (Thin.overhead Q k))]
    with s late fit
  obtain ⟨n,hn,tests⟩ := late.exists
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨E,_,_,ι,_,V,a,y,t⟩ := tests k fit
  have lo := t.all _ id
  rw [value] at lo
  refine ⟨_,inferInstance,inferInstance,H,i,J,hPF,hred,E,inferInstance,inferInstance,
    ι,inferInstance,n,inferInstance,V,a,y,t.adm,?_,_,tops Q s.m k y,
    fun _ _ eq => funext fun j => congrArg (high Q s.m k) (eq j),lo⟩
  simpa only [Radix.limit_eq] using t.small

variable [IsGalois ℚ K]

theorem no_excess (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨C,L,h⟩ := supply Q hq sa
  exact PriceBridge.clash ((slots_iff Q.q_one_lt L _).mp le_rfl) (h (slots Q.q L))

theorem control : AxisSparse.Control := PriceBridge.to_control no_excess

theorem field (F : Type) [Field F] [NumberField F] :
    ArtinPrimitiveRootsConjecture.DedekindZetaRH F :=
  FieldTarget.Recovery.strip control F

theorem statement : _root_.ExtendedRiemannHypothesis.Statement :=
  FieldTarget.Recovery.conclusion (FieldTarget.Recovery.line control)

#print axioms slots_iff
#print axioms value
#print axioms supply
#print axioms no_excess
#print axioms control
#print axioms field
#print axioms statement
end ByDigits
end OrbArithmetic

