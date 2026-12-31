import SuperZeta.MellinCylinderRotation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace SuperZeta.ClockRadius31
open Real MellinRootPeeling QuartetShiftContinuation MellinCylinderRotation
set_option maxHeartbeats 1400000

def δ : ℝ := 1 / exp 1 - 1 / π

theorem delta_bounds : 0.04956 < δ ∧ δ < 0.04958 := by
  unfold δ
  have a := div_lt_div_of_pos_left (show (0:ℝ) < 1 by norm_num) (exp_pos 1) exp_one_lt_d9
  have b := div_lt_div_of_pos_left (show (0:ℝ) < 1 by norm_num)
    (show (0:ℝ) < 2.7182818283 by norm_num) exp_one_gt_d9
  have c := div_lt_div_of_pos_left (show (0:ℝ) < 1 by norm_num) pi_pos pi_lt_d6
  have d := div_lt_div_of_pos_left (show (0:ℝ) < 1 by norm_num)
    (show (0:ℝ) < 3.141592 by norm_num) pi_gt_d6
  constructor <;> linarith

/-- Split the exponential so the tangent bound at -0.08 suffices twice. -/
theorem exp_bound : (7500000:ℝ) < exp 15.84 := by
  have a : (2.71828:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have b : (0.92:ℝ) ≤ exp (-0.08) := by linarith [add_one_le_exp (-0.08)]
  rw [show (15.84:ℝ) = (16:ℕ) * (1:ℝ) + (-0.08 + -0.08) by norm_num,
    exp_add,exp_natCast_mul,exp_add]
  exact lt_of_lt_of_le (show (7500000:ℝ) < 2.71828^16 * (0.92 * 0.92) by norm_num)
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) a 16)
      (mul_le_mul b b (by norm_num) (exp_pos _).le) (by norm_num) (by positivity))

theorem angle {R : ℝ} (h : 1 < R) (hu : R ≤ 7500000) :
    0 < 2 * δ * log R ∧ 2 * δ * log R < π / 2 := by
  have hd : 0 < δ := by linarith [delta_bounds.1]
  have hl := log_pos h
  have hh : log R < 15.84 := (log_lt_iff_lt_exp (by linarith : 0 < R)).mpr (hu.trans_lt exp_bound)
  constructor
  · positivity
  · calc
      _ ≤ 2 * (0.04958:ℝ) * 15.84 := by gcongr <;> linarith [delta_bounds.2]
      _ < π / 2 := by linarith [pi_gt_d6]

theorem radius (n : ℕ) (hn : n < 2387323) :
    1 < ‖upper n‖ ∧ ‖upper n‖ ≤ 7500000 := by
  have hs := recovered_radius_strip n
  rw [recover_from_mellin_alone] at hs
  constructor
  · apply lt_of_lt_of_le _ hs.1
    nlinarith [pi_gt_three, mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  · have hn' : (n : ℝ) ≤ 2387322 := by exact_mod_cast (show n ≤ 2387322 by omega)
    apply hs.2.trans
    calc
      _ ≤ 3.141593 * ((2387322:ℝ)+1)+1 := by gcongr <;> linarith [pi_lt_d6]
      _ ≤ 7500000 := by norm_num

theorem first_arc (n : ℕ) (hn : n < 2387323) :
    0 < 2 * δ * logRadius n ∧ 2 * δ * logRadius n < π / 2 := by
  rw [logRadius,recover_from_mellin_alone]
  exact angle (radius n hn).1 (radius n hn).2

theorem positive_cos (n : ℕ) (hn : n < 2387323) :
    0 < cos (2 * δ * logRadius n) := by
  obtain ⟨h,g⟩ := first_arc n hn
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],g⟩

#print axioms delta_bounds
#print axioms exp_bound
#print axioms angle
#print axioms radius
#print axioms first_arc
#print axioms positive_cos
end SuperZeta.ClockRadius31
end

