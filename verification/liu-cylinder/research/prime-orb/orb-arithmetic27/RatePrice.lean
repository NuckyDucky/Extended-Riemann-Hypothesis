import RateBudget

/-! ## Price in terms of the actual logarithmic length -/
noncomputable section
namespace OrbArithmetic.Points
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory

variable {q d : ℕ} {P : ScaleParams} {s : Scale q P} {E a : ℝ}

lemma bill (hd : 0 < d) (he : 0 ≤ E) (s : Scale q P) :
    priceBound s 1 (slack s d E) s.m + 1/50*exp (-(s.m:ℝ)) ≤ 9*exp (-slack s d E) := by
  have bp : (0:ℝ) < s.b := by exact_mod_cast s.b_pos
  have mp : (0:ℝ) < s.m := by exact_mod_cast s.m_pos
  have lb : 0 ≤ log s.b := log_nonneg (by exact_mod_cast s.b_pos)
  have t := slack_le (s := s) hd he
  have lm : slack s d E ≤ log s.m := by
    rw [s.m_eq,Nat.cast_pow,log_pow]
    exact t.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 2 ≤ P.J by have := P.J_large;omega)) lb)
  have h1 : 1/(s.m:ℝ) ≤ exp (-slack s d E) := by
    rw [exp_neg,← one_div (exp _)]
    exact one_div_le_one_div_of_le (exp_pos _) ((le_log_iff_exp_le mp).mp lm)
  have h2 : 1/(s.b:ℝ)^39 ≤ exp (-slack s d E) := by
    rw [exp_neg,← one_div (exp _)]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [← le_log_iff_exp_le (by positivity),log_pow]
    norm_num
    linarith only [t,lb]
  have h3 : exp (-(s.m:ℝ)) ≤ exp (-slack s d E) :=
    exp_le_exp.mpr (neg_le_neg (lm.trans (log_le_self mp.le)))
  rw [priceBound,pow_one]
  linarith only [h1,h2,h3,exp_pos (-slack s d E)]

open private tlog height_error from OrbitSchedule

lemma slack_growth (q : ℕ) (P : ScaleParams) (d C : ℕ)
    (ha : a < P.c^2/d) :
    ∀ᶠ s in Scale.large q P, a*log s.m + log 9 ≤ slack s d (C*√(log s.m)) := by
  let u := P.c^2 / d - a
  have up : 0 < u := sub_pos.mpr ha
  let v : ℝ := 4*d+13+log 9
  have vp : 0 ≤ v := by
    have hg := log_nonneg (show (1:ℝ) ≤ 9 by norm_num)
    unfold v;positivity
  filter_upwards [tlog.eventually (eventually_ge_atTop 1),
    tlog.eventually (height_error ((C:ℝ)+v) up)] with s hl h
  have t : 1 ≤ log s.m := hl
  have r := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr t) vp
  have b := div_le_div_of_nonneg_right (length_lower s) (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  rw [mul_div_right_comm] at b
  change (C+v)*√(log s.m)+2 ≤ u * log s.m at h
  unfold slack
  unfold u v at h
  unfold v at r
  linarith only [h,b,r]

lemma slack_price {s : Scale q P} (hd : 0 < d) (he : 0 ≤ E)
    (growth : a * log s.m + log 9 ≤ slack s d E) :
    priceBound s 1 (slack s d E) s.m + 1/50*exp (-(s.m:ℝ)) ≤ (s.m:ℝ)^(-a) := by
  have mp : (0:ℝ) < s.m := by exact_mod_cast s.m_pos
  refine (bill hd he s).trans ?_
  rw [Real.rpow_def_of_pos mp]
  calc
    _ = exp (log 9 + -slack s d E) := by rw [exp_add,exp_log (by norm_num : (0:ℝ)<9)]
    _ ≤ _ := exp_le_exp.mpr (by linarith only [growth])

#print axioms bill
#print axioms slack_growth
#print axioms slack_price
end OrbArithmetic.Points
