import LayerBound

/-! ## Exponent and surplus on a high family -/
noncomputable section
namespace OrbArithmetic.Directions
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
open OrbArithmetic.Points OrbArithmetic.Layers
open OAI.NumberTheory.Transcendence.Arith

open private tlog height_error eventually_log from OrbitSchedule
variable {a : ℝ} {k d r : ℕ}

lemma growth (q : ℕ) (P : ScaleParams) (C : ℕ) (hd : 0 < d) (hr : 0 < r)
    (ha : a < k*P.c^2/d) :
    ∀ᶠ s in Scale.large q P, required d (C*√(log s.m)) (a*log s.m + log 9 + log r) ≤
      k * (s.H.logLength-1) := by
  let u := k*P.c^2 - a*d
  have up : 0 < u := sub_pos.mpr ((lt_div_iff₀ (by positivity : (0:ℝ)<d)).mp ha)
  let v : ℝ := d*(4*d+13+log 9+log r)+k
  have vp : 0 ≤ v := by
    have hg := log_nonneg (show (1:ℝ) ≤ 9 by norm_num)
    have hr' := log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast hr)
    unfold v;positivity
  filter_upwards [tlog.eventually (eventually_ge_atTop 1),
    tlog.eventually (height_error ((d:ℝ)*C+v) up)] with s hl h
  have t : 1 ≤ log s.m := hl
  have e := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr t) vp
  have b := mul_le_mul_of_nonneg_left (length_lower s) (Nat.cast_nonneg k : (0:ℝ) ≤ _)
  change (d*C+v)*√(log s.m)+2 ≤ u * log s.m at h
  rw [required_eq]
  unfold u v at h
  unfold v at e
  linarith only [h,b,e]

lemma fits (q : ℕ) (P : ScaleParams) (C : ℕ) (hr : 0 < r) (a : ℝ) {B : ℝ} (hb : 1 ≤ B) :
    ∀ᶠ s in Scale.large q P, C*√(log s.m) + (a*log s.m + log 9) + log r + B ≤ s.b := by
  let v : ℝ := log 9 + log r + B
  have vp : 0 ≤ v :=
    add_nonneg (add_nonneg (log_nonneg (by norm_num))
      (log_nonneg (by exact_mod_cast hr))) (zero_le_one.trans hb)
  filter_upwards [tlog.eventually (eventually_ge_atTop 1),eventually_log (C+a+v)]
    with s h hs
  have le : 1 ≤ log s.m := h
  have sq : √(log s.m) ≤ log s.m := by
    nlinarith only [le,sq_sqrt (zero_le_one.trans le)]
  have z := mul_le_mul_of_nonneg_left le vp
  unfold v at z hs
  linarith only [hs,z,mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg C : (0:ℝ) ≤ _)]

lemma power {m : ℕ} (hm : 0 < m) (a : ℝ) :
    9*exp (-(a*log m+log 9)) = (m:ℝ)^(-a) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hm : (0:ℝ) < m),
    show (9:ℝ)*exp (-(a*log m+log 9)) = exp (log 9 + -(a*log m+log 9)) by
      rw [exp_add,exp_log (by norm_num : (0:ℝ)<9)]]
  congr 1
  ring

#print axioms growth
#print axioms fits
#print axioms power
end OrbArithmetic.Directions
