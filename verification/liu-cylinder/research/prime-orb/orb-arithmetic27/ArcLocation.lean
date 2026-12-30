import ArcSetup

/-! ## Location and cost of an arbitrary continuous prime scale -/
noncomputable section
namespace OrbArithmetic.Varying
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OrbArithmetic.Thin
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams} {q : ℕ}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open Points
variable {D : ℕ} {T : ℝ}

namespace Grid
variable (G : Grid q D T)

include G in
lemma ht : 1 ≤ T := G.hm.trans G.lm

lemma index (G : Grid q D T) : exp (T/2) ≤ (G.m:ℝ)*(q*T^D)^51 := by
  have hb : 0 < (G.b:ℝ) := by linarith [G.hb8]
  have hm : 0 < (G.m:ℝ) := by linarith [G.hm8]
  calc
    _ ≤ (G.m:ℝ)*(G.b:ℝ)^51 := by
      apply (le_log_iff_exp_le (by positivity)).mp
      rw [log_mul hm.ne' (by positivity),log_pow]
      push_cast
      linarith only [G.right,G.hb]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le G.small _) hm.le

lemma price {A : ℝ} (ha : 0 < A) :
    A*log G.m/G.m ≤ (A*(q:ℝ)^51)*T^(D*51+1)/exp (T/2) := by
  have hm : 0 < (G.m:ℝ) := by linarith [G.hm8]
  have hT := zero_lt_one.trans_le G.ht
  have hL := zero_lt_one.trans_le G.hm
  rw [div_le_div_iff₀ hm (exp_pos _)]
  calc
    _ ≤ A*T*((G.m:ℝ)*(q*T^D)^51) :=
      mul_le_mul (mul_le_mul_of_nonneg_left G.lm ha.le) G.index (exp_pos _).le
        (by positivity)
    _ = _ := by rw [pow_succ T (D*51),pow_mul T D 51,mul_pow]; ring

lemma count : exp (30*T) ≤ (G.m:ℝ)^95 := by
  have hm : 0 < (G.m:ℝ) := by linarith [G.hm8]
  apply (le_log_iff_exp_le (by positivity)).mp
  rw [log_pow]
  push_cast
  linarith only [G.lower_log,G.hm]

lemma room : (log G.m)^D ≤ (G.b:ℝ) :=
  (pow_le_pow_left₀ (zero_le_one.trans G.hm) G.lm D).trans G.large

lemma location {s : Scale q sa} (eb : s.b = G.b) (em : s.m = G.m)
    {t : ℝ} (ht : t ∈ Set.Icc T (2*T)) :
    -t ∈ domain s (exp ((s.m:ℝ)^2)) := by
  have hb : 0 < (G.b:ℝ) := by linarith [G.hb8]
  have hm : 0 < (G.m:ℝ) := by linarith [G.hm8]
  unfold domain
  rw [Set.mem_ofPred_eq,s.X_eq,eb,em]
  constructor
  · rw [← log_le_iff_le_exp (by positivity),log_div hb.ne' (by positivity),log_exp]
    have h8 := G.hm8
    have sq : 7 * G.m ≤ (G.m:ℝ)^2 := by nlinarith
    linarith only [ht.2,G.lower_log,G.lb_lm,log_le_self hm.le,sq]
  · rw [← le_log_iff_exp_le (by positivity),log_div hb.ne' (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    linarith only [G.left,ht.1]

end Grid
#print axioms Grid.price
#print axioms Grid.location
end OrbArithmetic.Varying
