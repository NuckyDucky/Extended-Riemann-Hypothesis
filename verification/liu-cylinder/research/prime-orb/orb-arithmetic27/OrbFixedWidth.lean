import OrbMerge
import OrbPulse

/-!
## One constant covers all corrected widths

For a digit k positions from the end, the variable part of its width
is bounded by q (4 log(k+A))^4. The carry gets a fixed additive
allowance independent of the number of positions, the scale and the suffix.
-/
noncomputable section
namespace OrbArithmetic.Thin
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

open private low from OrbitFits

lemma width_nonneg (Q : DigitPrime K) (x : ℝ) : 0 ≤ pulseWidth Q x := by
  unfold pulseWidth
  positivity

lemma fixed_loss (Q : DigitPrime K) {A : ℝ} (ha : 1 ≤ A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℝ, 1 ≤ k →
      Q.C + pulseWidth Q (k+A) + log 2 + log (k^2) ≤ Q.c*k + M := by
  have half := half_pos Q.c_pos
  obtain ⟨L,hl⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
    ((OrbitFits.polylog ((Q.q:ℝ) * 4^4) 4 half).and (OrbitFits.polylog 2 1 half)))
  have hL := (hl L le_rfl).1
  have hl2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have hq := Q.c_pos
  have hc := Q.C_pos
  have ha' : 0 < A := by linarith
  let M := Q.C + log 2 + Q.c*(A+L)
  have hLpos : 0 < L := by linarith
  refine ⟨M,by unfold M; positivity,?_⟩
  intro k hk
  let x := max (k+A) L
  obtain ⟨_,hp,ht⟩ := hl x (le_max_right ..)
  rw [pow_one] at ht
  have hax : k+A ≤ x := le_max_left ..
  have hlog : log (k+A) ≤ log x := log_le_log (by linarith) hax
  have hlog' : log k ≤ log x := log_le_log (by linarith) (by linarith)
  have hx : x ≤ k+A+L := by unfold x; exact max_le (by linarith) (by linarith)
  have hpow := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_nonneg (by linarith)) hlog 4) (by positivity : 0 ≤ (Q.q:ℝ)*4^4)
  rw [log_pow]
  unfold M pulseWidth
  push_cast
  linarith only [hp,ht,hlog',hpow,mul_le_mul_of_nonneg_left hx hq.le]

def fixed (b : ℕ) (M : ℝ) (hm : 0 ≤ M) : Plan := ⟨b,M,hm⟩

def overhead (Q : DigitPrime K) (b : ℕ) : ℝ := (b:ℝ) * Q.c + Q.C

lemma overhead_pos (Q : DigitPrime K) (b : ℕ) : 0 < overhead Q b := by
  unfold overhead
  have := Q.c_pos
  have := Q.C_pos
  positivity

lemma out_fixed (Q : DigitPrime K) (b : ℕ) {M : ℝ} (hm : 0 ≤ M) (m : ℕ) :
    outWidth (fixed b M hm) Q m = m*Q.c + overhead Q b := by
  simp only [outWidth,fixed,overhead,add_mul,add_assoc]

lemma fits_fixed (Q : DigitPrime K) (b : ℕ) {M : ℝ} (hm : 0 ≤ M) :
    ∀ᶠ s in Scale.large Q.q sa, outWidth (fixed b M hm) Q s.m ≤
      widthAt (fixed b M hm) Q s s.m := by
  filter_upwards [(Scale.tendsto_m_real.atTop_mul_const Q.c_pos).eventually
    (eventually_ge_atTop (overhead Q b))] with s hs
  have hN : 2 * (s.m:ℝ) ≤ s.N := by
    rw [Scale.N,Nat.cast_mul,Nat.cast_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith only [show 2 ≤ (s.b:ℝ) by exact_mod_cast s.b_ge]) (Nat.cast_nonneg _)
  rw [out_fixed]
  change _ ≤ s.N * Q.c + M + credit s.N s.m
  linarith only [hs,mul_le_mul_of_nonneg_right hN Q.c_pos.le,hm,credit_nonneg s.m_le_N]

#print axioms fixed_loss
#print axioms fits_fixed
end OrbArithmetic.Thin
