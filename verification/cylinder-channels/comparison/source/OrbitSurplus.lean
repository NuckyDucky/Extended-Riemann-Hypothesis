import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite thresholds for the last carry

For a fourth-root slack y, the available digit count is floor(y²).
Completing the inequality in y preserves the loss of less than one
digit and gives an explicit base condition for any requested margin.
The choices of slack and digit count are from OpenAI math, DigitSum/Estimates.
-/
namespace FieldTarget.OrbitSurplus
open Filter Real

noncomputable def threshold (r t v : ℝ) : ℝ := (1 + (|r|+|t|)/v)^4

theorem carry_at {r t v x : ℝ} (hv : 0 < v) (hx : threshold r t v ≤ x) :
    r + t * √(√x) ≤ v * (⌊√x⌋₊ : ℝ) := by
  let u := 1 + (|r|+|t|)/v
  let y := √(√x)
  have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
  have h2 : u^2 ≤ √x :=
    Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hx)
  have hy : u ≤ y := Real.le_sqrt_of_sq_le h2
  have hy1 : 1 ≤ y := hu.trans hy
  have h : |r| + |t| ≤ (y-1)*v :=
    (div_le_iff₀ hv).mp (by unfold u at hy; linarith only [hy])
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ y by linarith)
  have hf := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (√x)) hv
  have hy2 : y^2 = √x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hr := mul_le_mul_of_nonneg_left hy1 (abs_nonneg r)
  have ht := mul_le_mul_of_nonneg_right (le_abs_self t) (show 0 ≤ y by linarith)
  have hvy := mul_le_mul_of_nonneg_left hy1 hv.le
  change r + t * y ≤ _
  linarith only [hm,hr,ht,hf,hvy,le_abs_self r,congrArg (v * ·) hy2]

theorem width_at {a b c x : ℝ} (ha : 0 ≤ a) (hc : a < c)
    (hx : (|b|/(c-a))^2 ≤ x) :
    (⌊√x⌋₊ : ℝ) * a + b ≤ c * √x := by
  have h := (div_le_iff₀ (sub_pos.mpr hc)).mp (Real.le_sqrt_of_sq_le hx)
  have he := mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg x)) ha
  linarith only [h,he,le_abs_self b]

theorem reserve (r t : ℝ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ m : ℕ in atTop, r + t * √(√(log m)) ≤ v * (⌊√(log m)⌋₊ : ℝ) := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (threshold r t v))] with m h
  exact carry_at hv h

theorem width {a c : ℝ} (ha : 0 ≤ a) (hc : a < c) (b : ℝ) :
    ∀ᶠ m : ℕ in atTop, (⌊√(log m)⌋₊ : ℝ) * a + b ≤ c * √(log m) := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop ((|b|/(c-a))^2))] with m h
  exact width_at ha hc h

theorem one_digit : ∀ᶠ m : ℕ in atTop, (1:ℝ) ≤ (⌊√(log m)⌋₊ : ℝ) := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with m h
  have hlog : 1 ≤ log m := h
  have hs : 1 ≤ √(log m) := Real.le_sqrt_of_sq_le (by simpa using hlog)
  exact_mod_cast Nat.le_floor (show ((1:ℕ):ℝ) ≤ √(log m) by simpa using hs)

end FieldTarget.OrbitSurplus

#print axioms FieldTarget.OrbitSurplus.carry_at
#print axioms FieldTarget.OrbitSurplus.width_at
#print axioms FieldTarget.OrbitSurplus.reserve
#print axioms FieldTarget.OrbitSurplus.width
#print axioms FieldTarget.OrbitSurplus.one_digit
