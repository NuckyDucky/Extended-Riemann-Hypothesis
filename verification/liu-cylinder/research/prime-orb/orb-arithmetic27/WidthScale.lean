import Width74

/-! ## Filling a real width with a whole number of binary choices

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

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
  {Q : DigitPrime K} {x : ℝ}

def places (Q : DigitPrime K) (x : ℝ) := ⌊(x-Q.C)/Q.c⌋₊
def capacityBits (Q : DigitPrime K) (x : ℝ) := ⌊places Q x * log Q.q / log 2⌋₊

lemma places_fit (hx : Q.C ≤ x) : overhead Q (places Q x) ≤ x := by
  have h := (le_div_iff₀ Q.c_pos).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx) Q.c_pos.le))
  exact le_sub_iff_add_le.mp h

lemma bits_fit (Q : DigitPrime K) (x : ℝ) :
    2^capacityBits Q x ≤ Q.q ^ places Q x := by
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have hq : 1 < (Q.q:ℝ) := by exact_mod_cast Q.q_one_lt
  have h := (le_div_iff₀ h2).mp (Nat.floor_le
    (div_nonneg (mul_nonneg (Nat.cast_nonneg (places Q x)) (log_pos hq).le) h2.le))
  have r := zero_lt_one.trans hq
  have eq : (2:ℝ)^capacityBits Q x ≤ (Q.q:ℝ)^places Q x := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    exact h
  exact_mod_cast eq

lemma lower_bits (Q : DigitPrime K) (x : ℝ) :
    (Module.finrank ℚ K:ℝ)*(x-Q.C) - log Q.q - log 2 < capacityBits Q x * log 2 := by
  let d := Module.finrank ℚ K
  have hd : 0 < (d:ℝ) := by exact_mod_cast Module.finrank_pos
  have eq : Q.c*(d:ℝ) = log Q.q := div_mul_cancel₀ _ hd.ne'
  have a : x-Q.C < ((places Q x:ℝ)+1) * Q.c :=
    (div_lt_iff₀ Q.c_pos).mp (Nat.lt_floor_add_one _)
  have b : places Q x * log Q.q < ((capacityBits Q x:ℝ)+1) * log 2 :=
    (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp (Nat.lt_floor_add_one _)
  have h := mul_lt_mul_of_pos_right a hd
  rw [mul_assoc,eq] at h
  change (d:ℝ)*(x-Q.C) - log Q.q - log 2 < _
  linarith only [b,h]

lemma monotone_cost (d : ℕ) {a b : ℝ} (ha : 0 ≤ a) (le : a ≤ b) :
    Width.cost d a ≤ Width.cost d b := by
  unfold Width.cost
  gcongr

lemma room_eventually (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, C * √(log s.m) ≤ s.m * Q.c := by
  have hq := Q.c_pos
  filter_upwards [Scale.tendsto_m_real.eventually
    (eventually_ge_atTop (((C:ℝ)/Q.c)^2))] with s h
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hc := (div_le_iff₀ hq).mp
    ((le_sqrt (by positivity) hm.le).mpr h)
  calc
    _ ≤ C * √(s.m:ℝ) := mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (log_le_self hm.le)) (by positivity)
    _ ≤ (√(s.m:ℝ) * Q.c)*√(s.m:ℝ) := mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)
    _ = _ := by rw [mul_right_comm,mul_self_sqrt hm.le]

theorem q_million {q : ℕ} (h : 1000000 ≤ q) :
    2^79 ≤ q^4 ∧ 2^81 ≤ q^5 := by
  exact ⟨le_trans (by decide +kernel : 2^79 ≤ (1000000:ℕ)^4) (Nat.pow_le_pow_left h _),
    le_trans (by decide +kernel : 2^81 ≤ (1000000:ℕ)^5) (Nat.pow_le_pow_left h _)⟩

#print axioms places_fit
#print axioms bits_fit
#print axioms lower_bits
#print axioms monotone_cost
#print axioms room_eventually
#print axioms q_million
end OrbArithmetic.Spectrum
