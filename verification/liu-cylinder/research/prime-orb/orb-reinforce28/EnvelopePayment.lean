import BudgetLabels
import EnvelopeSeeds
import OrbSharper

/-! ## Reprice both half channels with the original high offsets

The old precision saving is retained. The two explicit slack schedules below
are applied to the same digit suppliers. An upper allowance for the old
carry log is compared to an upper bound on the actual new carry log.
-/
noncomputable section
namespace OrbArithmetic
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum
open OrbArithmetic.Thin
open OrbArithmetic.Sectors (mirror)
open scoped Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1250000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

namespace Half
/-- The original and shortened allocations, matched at the same cutoff.
L is not moved when the new inequality is applied. -/
theorem Offers.both (offers : Offers Q sa G J) (hq : 1000000 ≤ Q.q) {L : ℝ}
    (good : PrimeOrb.Envelope.Good Q.q Q.c L) :
    ∃ (I : ℕ) (A M B : ℝ) (hm : 0 ≤ M) (hb : 0 ≤ B),
      20000600 ≤ I ∧ exp Q.q ≤ A ∧
      M = PrimeOrb.Envelope.before Q.c Q.C A L ∧
      B = PrimeOrb.Envelope.charge Q.q Q.c Q.C A L ∧
      B + Q.c * exp Q.q / 2 ≤ M ∧
      BudgetSupply Q sa G J I M hm ∧ BudgetSupply Q sa G J I B hb := by
  obtain ⟨I,A,hi,ha,hx,provide⟩ := offers
  have hg : 4 ≤ log (max A L) := by
    have h := log_le_log (exp_pos Q.q) (hx.trans (le_max_left _ L))
    rw [log_exp] at h
    exact le_trans (by exact_mod_cast (show 4 ≤ Q.q by omega)) h
  let M := PrimeOrb.Envelope.before Q.c Q.C A L
  let B := PrimeOrb.Envelope.charge Q.q Q.c Q.C A L
  have hb : 0 ≤ B := PrimeOrb.Envelope.positive (Nat.cast_nonneg _) Q.C_pos.le good
  have saved : B + Q.c * exp Q.q / 2 ≤ M :=
    le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx Q.c_pos.le) (by norm_num)))
        (PrimeOrb.Envelope.saving Q.C Q.c_pos ha good)
  have le : B ≤ M := (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg Q.c_pos.le (exp_pos _).le) (by norm_num))).trans saved
  have spend : ∀ k : ℝ, 1 ≤ k →
      Q.C + pulseWidth Q (k+A) + log 2 + log (k^2) ≤ Q.c*k + B :=
    PrimeOrb.Envelope.fits Q.C (Nat.cast_nonneg _) Q.c_pos ha good hg
  exact ⟨I,A,M,B,hb.trans le,hb,hi,hx,rfl,rfl,saved,
    provide M _ (fun k hk => (spend k hk).trans (add_le_add le_rfl le)),provide B hb spend⟩

end Half

namespace Channel

theorem side_saving (Q : DigitPrime K) {M B v : ℝ} {hm : 0 ≤ M} {hb : 0 ≤ B}
    (D : ℕ) (h : B + Q.c * v / 2 ≤ M) :
    err (fixed 0 B hb) Q D + v * log Q.q / 2 ≤ err (fixed 0 M hm) Q D := by
  have hd : 0 < (Module.finrank ℚ K:ℝ) := by
    exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
  have ec : (Module.finrank ℚ K : ℝ) * Q.c = log Q.q := by
    change _ * (log Q.q / (Module.finrank ℚ K:ℝ)) = _
    field_simp
  unfold err
  simp only [fixed]
  linear_combination (Module.finrank ℚ K:ℝ) * h - (v/2) * ec

/-- Charging an additional t log q to an already nonnegative cost can
only increase its integer threshold by at least floor(100 t). -/
theorem delay {q : ℕ} (hq : 1 < q) {V M v : ℝ} (hv₀ : 0 ≤ v) (hv : 0 ≤ V)
    (hs : V + v * log q ≤ M) :
    PrimeOrb.Charge.first q V + ⌊100*v⌋₊ ≤ PrimeOrb.Charge.first q M := by
  rw [← PrimeOrb.Charge.translate hq hv]
  apply PrimeOrb.Charge.monotone hq
  have he := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ 100*v))
    (log_pos (show 1 < (q:ℝ) by exact_mod_cast hq)).le
  linarith only [he,hs]

/-- The cutoff may be supplied by any valid estimate. Both sides of the
comparison use that exact same value. -/
theorem rate_labels (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) {R : ℝ}
    (good : PrimeOrb.Envelope.Good Q.q Q.c R)
    {v : ℝ} (hv : 0 ≤ v) (hdrop : ∀ A, exp Q.q ≤ A →
      PrimeOrb.Envelope.charge Q.q Q.c Q.C A R + Q.c*v/2 ≤
        PrimeOrb.Envelope.before Q.c Q.C A R) :
    ∃ (C₀ I I' : ℕ) (M L : ℝ),
      L + 7 * log Q.q + 16000479999/100 + v * log Q.q < M ∧
      PrimeOrb.Charge.first Q.q L + 700 + ⌊16000479999 / log Q.q⌋₊ + ⌊100*v⌋₊ ≤
        PrimeOrb.Charge.first Q.q M ∧
      Allows Q sa G J C₀ (fun _ => M) ∧ Allows Q sa G J C₀ (fun s => L + remainder Q I I' s) := by
  obtain ⟨I,A,M,B,hm,hb,hI,ha,em,eb,_,h,g⟩ :=
    (Half.envelope_supply Q hq sa G J).both hq good
  obtain ⟨I',A',M',B',hm',hb',hI',ha',em',eb',_,h',g'⟩ :=
    (Half.envelope_supply Q hq sa (mirror G) (mirror J)).both hq good
  have drop : B + Q.c*v/2 ≤ M := by rw [eb,em]; exact hdrop A ha
  have drop' : B' + Q.c*v/2 ≤ M' := by rw [eb',em']; exact hdrop A' ha'
  let U := fixed 0 M hm
  let U' := fixed 0 M' hm'
  let V := fixed 0 B hb
  let V' := fixed 0 B' hb'
  let a := oldLoss Q U U' I I'
  let b := oldLoss Q V V' I I'
  let l := newLoss Q V V' I I'
  have step : b + v * log Q.q ≤ a := by
    unfold a b oldLoss U U' V V'
    linear_combination side_saving (hm:=hm) (hb:=hb) Q I drop +
      side_saving (hm:=hm') (hb:=hb') Q I' drop'
  have main := actual_saving hq V V' hI hI'
  have nn (u : Plan) (i : ℕ) : 0 ≤ durable u Q i := by
    have hfee : 0 ≤ fee u Q := by
      unfold fee
      cases Nat.card (WidthBox K (u.slack + AxisLedger.carryOverhead Q)) with
      | zero => simp
      | succ n => exact log_nonneg (by exact_mod_cast Nat.succ_pos n)
    exact add_nonneg (mul_nonneg (inv_nonneg.mpr
      (zero_le_one.trans (PrimeOrb.Reserve.offset_one Q.q_one_lt))) (penalty_nonneg Q i)) hfee
  have hpacket : 0 ≤ cost Q := by
    unfold cost
    cases Nat.card (Packet Q) with
    | zero => simp
    | succ n => exact log_nonneg (by exact_mod_cast Nat.succ_pos n)
  have pos : 0 ≤ l := add_nonneg (add_nonneg (nn V I) (nn V' I')) hpacket
  have smaller : l + 7 * log Q.q + 16000479999/100 < b := main.1
  have hp : 0 ≤ b := by linarith only [pos,smaller,log_q_pos Q]
  have slots := delay Q.q_one_lt hv hp step
  refine ⟨_,I,I',a,l,?_,?_,reference_labels h.original h'.original,repriced_labels g g'⟩
  · exact lt_of_lt_of_le (add_lt_add_left smaller _) step
  · exact le_trans (Nat.add_le_add_right main.2 _) slots

theorem compact_labels (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) {R : ℝ}
    (good : PrimeOrb.Envelope.Good Q.q Q.c R) :
    ∃ (C₀ I I' : ℕ) (M L : ℝ),
      L + 7 * log Q.q + 16000479999/100 + exp Q.q * log Q.q < M ∧
      PrimeOrb.Charge.first Q.q L + 700 + ⌊16000479999 / log Q.q⌋₊ + ⌊100*exp Q.q⌋₊ ≤
        PrimeOrb.Charge.first Q.q M ∧
      Allows Q sa G J C₀ (fun _ => M) ∧ Allows Q sa G J C₀ (fun s => L + remainder Q I I' s) := by
  apply rate_labels Q hq sa G J good (exp_pos _).le
  intro A ha
  have hq' : 1000000 ≤ (Q.q:ℝ) := by exact_mod_cast hq
  have he := PrimeOrb.Envelope.gain_leads hq'
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he Q.c_pos.le) (by norm_num)))
    (PrimeOrb.Envelope.sharper Q.C hq' Q.c_pos ha good)

theorem sharp_labels (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) {R : ℝ}
    (good : PrimeOrb.Envelope.Good Q.q Q.c R) :
    ∃ (C₀ I I' : ℕ) (M L : ℝ),
      L + 7 * log Q.q + 16000479999/100 + PrimeOrb.Envelope.gain Q.q * log Q.q < M ∧
      PrimeOrb.Charge.first Q.q L + 700 + ⌊16000479999 / log Q.q⌋₊ + ⌊100*PrimeOrb.Envelope.gain Q.q⌋₊ ≤
        PrimeOrb.Charge.first Q.q M ∧
      Allows Q sa G J C₀ (fun _ => M) ∧ Allows Q sa G J C₀ (fun s => L + remainder Q I I' s) := by
  have hq' : 1000000 ≤ (Q.q:ℝ) := by exact_mod_cast hq
  have he := (exp_pos _).le.trans (PrimeOrb.Envelope.gain_leads hq')
  exact rate_labels Q hq sa G J good he
    (fun _ ha => PrimeOrb.Envelope.sharper Q.C hq' Q.c_pos ha good)

#print axioms sharp_labels
#print axioms rate_labels
#print axioms Half.Offers.both
#print axioms side_saving
#print axioms delay
#print axioms compact_labels
end Channel
end OrbArithmetic
