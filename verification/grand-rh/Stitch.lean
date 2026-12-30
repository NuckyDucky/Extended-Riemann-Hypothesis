import Mathlib

/-!
# Normalized translation filters

The input is a complex sequence of measurements. All results concern this
sequence directly and require no analytic model for the measurements.
-/

noncomputable section
open Finset
namespace GrandRH.Stitch

def S (w : ℕ → ℂ) (n : ℕ) := w (n + 1)

def B (i : ℕ) : ℝ := 9 * 4 ^ i

def P : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, w => w
  | j + 1, w => fun n =>
      (B (j + 1) * P j w n - S (P j w) n) / (B (j + 1) - 1 : ℂ)

def factor (i : ℕ) (z : ℂ) := (B i - z) / (B i - 1 : ℂ)

def response (J : ℕ) (z : ℂ) := ∏ j ∈ range J, factor (j + 1) z

theorem response_succ (J : ℕ) (z : ℂ) :
    response (J + 1) z = response J z * factor (J + 1) z :=
  prod_range_succ _ _

theorem geometric (J : ℕ) (a z : ℂ) (n : ℕ) :
    P J (fun m => a * z ^ m) n = a * z ^ n * response J z := by
  induction J generalizing n with
  | zero => simp [P, response]
  | succ J ih =>
    simp only [P, S, ih, response_succ, factor, pow_succ]
    ring

theorem gap (j : ℕ) : 35 * (4 : ℝ) ^ j ≤ B (j + 1) - 1 := by
  have h : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  unfold B
  rw [pow_succ]
  linarith

theorem gap_pos (j : ℕ) : 0 < B (j + 1) - 1 :=
  lt_of_lt_of_le (by positivity) (gap j)

theorem gap_ne (j : ℕ) : (B (j + 1) - 1 : ℂ) ≠ 0 := by
  exact_mod_cast (gap_pos j).ne'

theorem fixed (J : ℕ) (a : ℂ) (n : ℕ) : P J (fun _ => a) n = a := by
  have h : response J 1 = 1 := prod_eq_one fun j _ => div_self (gap_ne j)
  simpa [h] using geometric J a 1 n

theorem kill (J i : ℕ) (hi : 1 ≤ i) (hJ : i ≤ J) (a : ℂ) (n : ℕ) :
    P J (fun m => a * (B i : ℂ) ^ m) n = 0 := by
  rw [geometric]
  have h : response J (B i) = 0 := by
    apply prod_eq_zero (mem_range.mpr (show i - 1 < J by omega))
    simp [factor, Nat.sub_add_cancel hi]
  rw [h, mul_zero]

theorem translate (J : ℕ) (w : ℕ → ℂ) (n : ℕ) :
    P J (S w) n = S (P J w) n := by
  induction J generalizing n with
  | zero => rfl
  | succ J ih =>
    simp only [S, P] at ih ⊢
    rw [ih, ih]

theorem linear (J : ℕ) (a b : ℂ) (w v : ℕ → ℂ) (n : ℕ) :
    P J (fun i => a * w i + b * v i) n = a * P J w n + b * P J v n := by
  induction J generalizing n with
  | zero => rfl
  | succ J ih =>
    simp only [P, S, ih]
    ring

theorem cross (J : ℕ) (a b z : ℂ) (m n : ℕ) :
    P J (fun i => a * z ^ i) m * (b * z ^ n) =
    P J (fun i => b * z ^ i) n * (a * z ^ m) := by
  rw [geometric, geometric]
  ring

theorem factor_bound (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖factor (j + 1) z - 1‖ ≤ 3 / 35 * (1 / 4 : ℝ) ^ j := by
  rw [factor, div_sub_one (gap_ne j), sub_sub_sub_cancel_left, norm_div,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (gap_pos j)]
  apply (div_le_iff₀ (gap_pos j)).mpr
  calc
    _ ≤ 3 := by
      refine (norm_sub_le _ _).trans ?_
      norm_num
      linarith
    _ = 3 / 35 * (1 / 4 : ℝ) ^ j * (35 * 4 ^ j) := by
      rw [div_pow, one_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (gap j) (by positivity)

theorem response_bound (J : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖response J z - 1‖ ≤ 4 / 31 * (1 - (1 / 4 : ℝ) ^ J) := by
  induction J with
  | zero => simp [response]
  | succ j ih =>
    have ht : 0 ≤ (1 / 4 : ℝ) ^ j := by positivity
    have hr : ‖response j z‖ ≤ 35 / 31 := by
      have h' := norm_add_le (response j z - 1) 1
      rw [sub_add_cancel, norm_one] at h'
      linarith
    rw [response_succ, show response j z * factor (j + 1) z - 1 =
      response j z - 1 + response j z * (factor (j + 1) z - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add ih (mul_le_mul hr (factor_bound j hz) (norm_nonneg _) (by norm_num))).trans ?_
    rw [pow_succ]
    linarith

theorem uniform (J : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖response J z - 1‖ ≤ 4 / 31 := by
  have ht : 0 ≤ (1 / 4 : ℝ) ^ J := by positivity
  linarith [response_bound J hz]

theorem nonzero (J : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2) : response J z ≠ 0 := by
  intro h
  have hu := uniform J hz
  rw [h, zero_sub, norm_neg, norm_one] at hu
  norm_num at hu

#print axioms geometric
#print axioms fixed
#print axioms kill
#print axioms translate
#print axioms linear
#print axioms cross
#print axioms factor_bound
#print axioms response_bound
#print axioms uniform
#print axioms nonzero
end GrandRH.Stitch
