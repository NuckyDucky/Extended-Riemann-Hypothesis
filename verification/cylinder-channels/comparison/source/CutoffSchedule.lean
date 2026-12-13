import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FieldTarget.PrimePairs.CutoffSchedule
open Filter Real
noncomputable section

/-- Interpolate the exact integer distance cutoff by the moving left endpoint.
The value at zero is chosen to keep the list monotone. -/
def start (ε : ℝ) (H : ℕ) := log ((max H 1 : ℕ) : ℝ) / ε

theorem start_nonneg {ε : ℝ} (he : 0 < ε) (H : ℕ) : 0 ≤ start ε H :=
  div_nonneg (log_nonneg (by exact_mod_cast le_max_right H 1)) he.le

theorem start_mono {ε : ℝ} (he : 0 < ε) : Monotone (start ε) := by
  intro i j hij
  refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) he.le
  · exact_mod_cast (show 0 < max i 1 by omega)
  · exact_mod_cast (show max i 1 ≤ max j 1 by omega)

theorem exp_start {ε : ℝ} (he : 0 < ε) {H : ℕ} (h : 1 ≤ H) :
    exp (ε * start ε H) = H := by
  unfold start
  rw [max_eq_left h, mul_div_cancel₀ _ he.ne', exp_log (by exact_mod_cast (show 0 < H by omega))]

private theorem poly (D : ℝ) {c ε θ : ℝ} (he : 0 < ε) (hl : θ < 1) :
    ∀ᶠ t : ℝ in atTop,
      256 * (1 + (D*(c*t))^2*(c*t)) ≤ exp ((2*ε*(1-θ))*t) := by
  let A := 256 * (1 + (D*c)^2*c)
  have h : (fun t : ℝ => A * t^3) =o[atTop] fun t => exp ((2*ε*(1-θ))*t) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_rpow_exp_pos_mul_atTop (↑(3 : ℕ) : ℝ)
        (show 0 < 2*ε*(1-θ) by have := sub_pos.mpr hl; positivity)).const_mul_left A
  filter_upwards [h.bound (by norm_num : (0:ℝ) < 1), eventually_ge_atTop (1:ℝ)] with t ht h1
  have hA : A * t^3 ≤ exp (2*ε*(1-θ)*t) :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, one_mul, abs_of_pos (exp_pos _)] using ht)
  refine le_trans ?_ hA
  unfold A
  linarith only [one_le_pow₀ (n := 3) h1]

/-- At a common right edge V, all but a short initial segment have exactly
the requested cutoff and a width strictly in the prescribed interval. -/
theorem schedule (D R : ℝ) {ε a b : ℝ} (he : 0 < ε) (ha : 0 < a)
    (hab : a < b) (hb : b < 1) :
    ∃ (T M : ℕ) (V : ℝ), 1 ≤ M ∧ 4 ≤ T ∧
      64*(M:ℝ)^2*(1+(D*V)^2*V) ≤ (T:ℝ)^2 ∧
      (∀ H < T, start ε H ≤ V) ∧
      ∀ H < T, M ≤ H →
        R < start ε H ∧ 0 < start ε H ∧
        (1+a)*start ε H < V ∧ V < (1+b)*start ε H := by
  let c := 1 + (a+b)/2
  let θ := 1 - (b-a)/8
  have hc : 1+a < c := by unfold c; linarith
  have hc' : 0 < c := by linarith
  have hl : 0 < θ := by unfold θ; linarith
  have hl' : θ < 1 := by unfold θ; linarith
  have hwidth : c < (1+b)*θ := by
    unfold c θ
    nlinarith only [hab, mul_pos (sub_pos.mpr hab) (sub_pos.mpr hb)]
  obtain ⟨t, hpoly, ht, hr, ht4⟩ := ((poly D (c := c) he hl').and
    ((eventually_gt_atTop (0 : ℝ)).and ((eventually_gt_atTop (R / θ)).and
      (eventually_gt_atTop (4/ε))))).exists
  have hrt : R < θ*t := by rw [mul_comm]; exact (div_lt_iff₀ hl).mp hr
  let T := ⌈exp (ε*t)⌉₊
  let M := ⌈exp (ε*(θ*t))⌉₊
  let V := c*t
  have hM : 1 ≤ M := Nat.ceil_pos.mpr (exp_pos _)
  have hT : 4 ≤ T := by
    have hh := (div_lt_iff₀ he).mp ht4
    have h4 : (4 : ℝ) ≤ T := le_trans (by linarith [add_one_le_exp (ε*t)] :
      (4 : ℝ) ≤ exp (ε*t)) (Nat.le_ceil _)
    exact_mod_cast h4
  have hstop (H : ℕ) (h : H < T) : start ε H < t := by
    have hH : ((max H 1 : ℕ) : ℝ) < exp (ε*t) := by
      exact Nat.lt_ceil.mp (show max H 1 < T by omega)
    unfold start
    rw [div_lt_iff₀ he, mul_comm t]
    exact (Real.log_lt_iff_lt_exp (by exact_mod_cast (show 0 < max H 1 by omega))).mpr hH
  refine ⟨T,M,V,hM,hT,?_,fun H h => (hstop H h).le.trans
    (le_mul_of_one_le_left ht.le (by linarith : 1 ≤ c)),?_⟩
  · have hceil : (M:ℝ) ≤ 2 * exp (ε*(θ*t)) := by
      have h1 : 1 ≤ exp (ε*(θ*t)) := one_le_exp (by positivity)
      have hm := Nat.ceil_lt_add_one (show 0 ≤ exp (ε*(θ*t)) from exp_nonneg _)
      unfold M
      linarith
    have hv : 0 ≤ V := mul_nonneg hc'.le ht.le
    calc
      _ ≤ 64*(2 * exp (ε*(θ*t)))^2*(1+(D*V)^2*V) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hceil 2)
            (by norm_num)) (by positivity)
      _ = (exp (ε*(θ*t)))^2 * (256*(1+(D*(c*t))^2*(c*t))) := by unfold V; ring
      _ ≤ (exp (ε*(θ*t)))^2 * exp ((2*ε*(1-θ))*t) :=
        mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
      _ = (exp (ε*t))^2 := by
        rw [sq, sq, ← exp_add, ← exp_add, ← exp_add]
        congr 1
        ring
      _ ≤ (T:ℝ)^2 := pow_le_pow_left₀ (exp_nonneg _) (Nat.le_ceil _) _
  · intro H hHT hHM
    have hlow : θ*t ≤ start ε H := by
      apply le_of_mul_le_mul_left _ he
      rw [← exp_le_exp, exp_start he (hM.trans hHM)]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hHM)
    have hu : 0 < start ε H := (mul_pos hl ht).trans_le hlow
    exact ⟨hrt.trans_le hlow, hu,
      (mul_lt_mul_of_pos_left (hstop H hHT) (by linarith : 0 < 1+a)).trans
        (mul_lt_mul_of_pos_right hc ht),
      (mul_lt_mul_of_pos_right hwidth ht).trans_le (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hlow (by linarith))⟩

end
end FieldTarget.PrimePairs.CutoffSchedule
#print axioms FieldTarget.PrimePairs.CutoffSchedule.start_nonneg
#print axioms FieldTarget.PrimePairs.CutoffSchedule.start_mono
#print axioms FieldTarget.PrimePairs.CutoffSchedule.exp_start
#print axioms FieldTarget.PrimePairs.CutoffSchedule.schedule
