import EnvelopePayment
import PulseSeeds
import OrbPacking

/-! ## Compare actual carry alphabets at the same two exponents

Three contracts on the same high seed and low exponents. First pay the
old upper allowances, then reprice the original boxes by actual cardinality,
then use the small boxes. The last transition uses an explicit injection.
-/

noncomputable section
namespace OrbArithmetic
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum
open OrbArithmetic.Thin
open OrbArithmetic.Sectors (mirror)
open PrimeOrb.Pulse PrimeOrb.Packing
open scoped Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1350000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

namespace Half

theorem PulseOffers.pair (offers : PulseOffers Q sa G J) (hq : 1000000 ≤ Q.q) {R : ℝ}
    (good : PrimeOrb.Envelope.Good Q.q Q.c R) :
    ∃ (I : ℕ) (A M B : ℝ) (hm : 0 ≤ M) (hb : 0 ≤ B),
      20000600 ≤ I ∧ exp Q.q ≤ A ∧
      M = PrimeOrb.Envelope.before Q.c Q.C A R ∧
      B = PrimeOrb.Envelope.charge Q.q Q.c Q.C (root A) R ∧
      (copies Q.q:ℝ)*Q.c + Q.C + log 2 ≤ M - B ∧
      BudgetSupply Q sa G J I M hm ∧ BudgetSupply Q sa G J I B hb := by
  obtain ⟨I,A,hi,_,ha,hinit,provide⟩ := offers
  let M := PrimeOrb.Envelope.before Q.c Q.C A R
  let B := PrimeOrb.Envelope.charge Q.q Q.c Q.C (root A) R
  have saved : (copies Q.q:ℝ)*Q.c + Q.C + log 2 ≤ M - B :=
    PrimeOrb.Pulse.room (by exact_mod_cast hq) Q.c_pos Q.C_pos.le ha hinit good
  have hb : 0 ≤ B := PrimeOrb.Envelope.positive (Nat.cast_nonneg _) Q.C_pos.le good
  have le : B ≤ M := by
    linarith only [saved,Q.C_pos,log_nonneg (by norm_num : (1:ℝ) ≤ 2),
      mul_nonneg (Nat.cast_nonneg (copies Q.q) : (0:ℝ) ≤ _) Q.c_pos.le]
  have spend : ∀ k : ℝ, 1 ≤ k →
      Q.C + pulseWidth Q (point Q.q A k) + log 2 + log (k^2) ≤ Q.c*k + B :=
    PrimeOrb.Pulse.schedule hq Q.c_pos ha good
  exact ⟨I,A,M,B,hb.trans le,hb,hi,ha,rfl,rfl,saved,
    provide M _ (fun k hk => (spend k hk).trans (add_le_add le_rfl le)),provide B hb spend⟩
end Half

namespace Channel

theorem carry_count (Q : DigitPrime K) {M B : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B)
    {j : ℕ} (save : (j:ℝ)*Q.c + Q.C + log 2 ≤ M-B) :
    let H := M + AxisLedger.carryOverhead Q
    let h := B + AxisLedger.carryOverhead Q
    Q.q^j * Nat.card (WidthBox K h) ≤ Nat.card (WidthBox K H) ∧
    Q.q^j * Nat.card (Difference K h) ≤ Nat.card (Difference K H) ∧
    fee (fixed 0 B hb) Q + j * log Q.q ≤ fee (fixed 0 M hm) Q := by
  let H := M + AxisLedger.carryOverhead Q
  let h := B + AxisLedger.carryOverhead Q
  have room : space Q j h H := by unfold space H h; linarith only [save]
  have hh : 0 ≤ h := add_nonneg hb (AxisRadix.allowance_nonneg Q _)
  have packed := boxes Q hh room
  exact ⟨packed.1,(differences Q hh room).1,packed.2⟩

theorem permanent (Q : DigitPrime K) {M B : ℝ} {hm : 0 ≤ M} {hb : 0 ≤ B}
    (I : ℕ) {j : ℕ} (save : (j:ℝ)*Q.c + Q.C + log 2 ≤ M-B) :
    durable (fixed 0 B hb) Q I + j * log Q.q ≤ durable (fixed 0 M hm) Q I := by
  unfold durable
  rw [add_assoc]
  exact add_le_add le_rfl (carry_count Q hm hb save).2.2

theorem actual_loss (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) {R : ℝ}
    (good : PrimeOrb.Envelope.Good Q.q Q.c R) :
    ∃ (C₀ I I' : ℕ) (M V L : ℝ),
      V + 7 * log Q.q + 16000479999/100 < M ∧
      L + 2 * (copies Q.q:ℝ) * log Q.q ≤ V ∧
      PrimeOrb.Charge.first Q.q V + 700 + ⌊16000479999 / log Q.q⌋₊ ≤
        PrimeOrb.Charge.first Q.q M ∧
      PrimeOrb.Charge.first Q.q L + 200 * copies Q.q ≤ PrimeOrb.Charge.first Q.q V ∧
      Allows Q sa G J C₀ (fun _ => M) ∧
      Allows Q sa G J C₀ (fun s => V + remainder Q I I' s) ∧
      Allows Q sa G J C₀ (fun s => L + remainder Q I I' s) := by
  obtain ⟨I,_,M,B,hm,hb,hI,_,_,_,save,h,g⟩ :=
    (Half.pulse_cap_supply Q hq sa G J).pair hq good
  obtain ⟨I',_,M',B',hm',hb',hI',_,_,_,save',h',g'⟩ :=
    (Half.pulse_cap_supply Q hq sa (mirror G) (mirror J)).pair hq good
  let U := fixed 0 M hm
  let U' := fixed 0 M' hm'
  let V := fixed 0 B hb
  let V' := fixed 0 B' hb'
  let a := oldLoss Q U U' I I'
  let b := newLoss Q U U' I I'
  let l := newLoss Q V V' I I'
  have base := actual_saving hq U U' hI hI'
  have step : l + 2 * (copies Q.q:ℝ) * log Q.q ≤ b := by
    unfold l b newLoss U U' V V'
    linear_combination permanent (hm:=hm) (hb:=hb) Q I save +
      permanent (hm:=hm') (hb:=hb') Q I' save'
  have nn (p : Plan) (i : ℕ) : 0 ≤ durable p Q i := by
    have hfee : 0 ≤ fee p Q := by
      unfold fee
      have h₁ : 1 ≤ (Nat.card (WidthBox K (p.slack + AxisLedger.carryOverhead Q)) : ℝ) :=
        by exact_mod_cast (Nat.card_pos (α:=WidthBox K (p.slack + AxisLedger.carryOverhead Q)))
      exact log_nonneg h₁
    exact add_nonneg (mul_nonneg (inv_nonneg.mpr
      (zero_le_one.trans (PrimeOrb.Reserve.offset_one Q.q_one_lt))) (penalty_nonneg Q i)) hfee
  have hpacket : 0 ≤ cost Q := by
    unfold cost
    cases Nat.card (Packet Q) with
    | zero => simp
    | succ n => exact log_nonneg (by exact_mod_cast Nat.succ_pos n)
  have pos : 0 ≤ l := add_nonneg (add_nonneg (nn V I) (nn V' I')) hpacket
  refine ⟨_,I,I',a,b,l,base.1,step,base.2,?_,reference_labels h.original h'.original,
    repriced_labels h h',repriced_labels g g'⟩
  rw [← PrimeOrb.Charge.translate Q.q_one_lt pos]
  apply PrimeOrb.Charge.monotone Q.q_one_lt
  push_cast
  linarith only [step]

#print axioms Half.PulseOffers.pair
#print axioms carry_count
#print axioms permanent
#print axioms actual_loss
end Channel
end OrbArithmetic
