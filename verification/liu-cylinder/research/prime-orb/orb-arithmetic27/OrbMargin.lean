import OrbExceptions

/-!
## Cost for all admissible data given a small margin above the height term
For any fixed η > 0 the count and the initial reserve both fit when the
excess numerator is (C+η)√log m. No packing bound on the answer is assumed.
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
open Topology

lemma margin (P : ScaleParams) (d : ℕ) (hd : 0 < d) (C : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop,
      need P d (C*x) (η/2*x) ≤ P.c*x^2 ∧
      C*x + reserve (need P d (C*x) (η/2*x)) (η/2*x) ≤ (C+η)*x := by
  let L := need P d C (η/2)
  have hp := (radius P).inner_pos
  have hL : 0 < L := need_pos P hd (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_id.const_mul_atTop P.c_pos).eventually (eventually_ge_atTop L),
    (tendsto_id.const_mul_atTop (show 0 < η/4 by positivity)).eventually
      (eventually_ge_atTop (1+log (8*(L+1)))),
    OrbitFits.polylog 1 1 (show 0 < η/4 by positivity)] with x h1 hx h2 h3
  change L ≤ P.c*x at hx
  change 1 + log (8*(L+1)) ≤ η/4*x at h2
  rw [one_mul,pow_one] at h3
  have h0 := zero_lt_one.trans_le h1
  let N := need P d (C*x) (η/2*x)
  have hn : 0 < N := need_pos P hd (by positivity) (by positivity)
  have hu : N ≤ L*x := by
    unfold N L need ask
    rw [div_mul_eq_mul_div _ (radius P).inner x, mul_right_comm _ (d:ℝ) x]
    apply div_le_div_of_nonneg_right _ hp.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    push_cast
    nlinarith only [h1,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d : (0:ℝ) ≤ _)]
  refine ⟨hu.trans ?_,?_⟩
  · rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx h0.le
  · have hlog := log_le_log (show 0 < 8*(N+1) by positivity)
      (show 8*(N+1) ≤ 8*(L+1)*x by linarith only [hu,h1])
    rw [log_mul (by positivity) h0.ne'] at hlog
    change C*x + (1+η/2*x + log (8*(N+1))) ≤ _
    linarith only [hlog,h2,h3]

omit [IsGalois ℚ K] in
lemma direct_error (Q : DigitPrime K) (sa : ScaleParams) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ s in Scale.large Q.q sa, priceBound s 1 (η/2*√(log s.m)) s.m +
      1/50*exp (-(s.m:ℝ)) ≤ ε := by
  have e := tendsto_exp_neg_atTop_nhds_zero
  have b : Tendsto (fun x : ℝ => 1 / x^39) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 39 ≠ 0))
  have w : Tendsto (fun s : Scale Q.q sa => η/2*√(log s.m)) (Scale.large Q.q sa) atTop :=
    (tendsto_sqrt_atTop.comp tlog).const_mul_atTop (half_pos hη)
  filter_upwards [Scale.tendsto_m_real.eventually (small_error hε),
    w.eventually (e.eventually (ge_mem_nhds (by positivity : 0 < ε/9))),
    Scale.tendsto_b_real.eventually (b.eventually (ge_mem_nhds (by positivity : 0 < ε/6)))]
    with s hm he hb
  change exp (-(η/2*√(log s.m))) ≤ ε/9 at he
  change 1/(s.b:ℝ)^39 ≤ ε/6 at hb
  unfold priceBound
  rw [pow_one]
  linarith only [hm,he,hb]

#print axioms margin
#print axioms direct_error
end OrbArithmetic.Windows
