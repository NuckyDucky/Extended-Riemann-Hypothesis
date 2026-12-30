import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PrimeOrb.Dickson29
open Polynomial

noncomputable def W (k j : ℕ) : ℤ[X] := dickson 1 ((k : ℤ)^2) j

theorem W_zero (k : ℕ) : W k 0 = 2 := by
  unfold W
  rw [dickson_zero]
  norm_num

theorem W_one (k : ℕ) : W k 1 = X := by
  exact dickson_one _ _

theorem W_step (k j : ℕ) :
    W k (j+2) = X * W k (j+1) - C ((k : ℤ)^2) * W k j := by
  unfold W
  rw [dickson_add_two]

theorem degree_bound (k j : ℕ) : (W k j).natDegree ≤ j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [W_zero]
  | one => simp [W_one]
  | more j h g =>
    rw [W_step]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      omega
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_C]
      omega

theorem eval_step (k j : ℕ) (z : ℤ) :
    (W k (j+2)).eval z = z * (W k (j+1)).eval z - (k : ℤ)^2 * (W k j).eval z := by
  rw [W_step, eval_sub, eval_mul, eval_X, eval_mul, eval_C]

private theorem energy (k j : ℕ) (z : ℤ) :
    (2 * (W k (j+1)).eval z - z * (W k j).eval z)^2 +
      (4 * (k : ℤ)^2 - z^2) * ((W k j).eval z)^2 =
      (4 * (k : ℤ)^2 - z^2) * (2 * (k : ℤ)^j)^2 := by
  induction j with
  | zero => norm_num [W_zero, W_one] <;> ring
  | succ j ih =>
    rw [eval_step k j z, pow_succ (k : ℤ) j]
    linear_combination (k : ℤ)^2 * ih

theorem eval_bound (k j : ℕ) (hk : 1 ≤ k) (z : ℤ) (hz : |z| ≤ 2 * (k : ℤ)) :
    |(W k j).eval z| ≤ 2 * (k : ℤ)^j := by
  have h : 0 ≤ 4 * (k : ℤ)^2 - z^2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs] at hs
    linarith
  rcases h.eq_or_lt with he | hi
  · induction j with
    | zero => norm_num [W_zero]
    | succ j ih =>
      have e := energy k j z
      rw [← he, zero_mul, zero_mul, add_zero, sq_eq_zero_iff, sub_eq_zero] at e
      have ha := congrArg abs e
      rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at ha
      have hb := mul_le_mul hz ih (abs_nonneg _) (by positivity)
      rw [pow_succ]
      linarith
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    apply (mul_le_mul_iff_right₀ hi).mp
    rw [← energy k j z]
    exact le_add_of_nonneg_left (sq_nonneg _)

#print axioms degree_bound
#print axioms eval_bound
end PrimeOrb.Dickson29
