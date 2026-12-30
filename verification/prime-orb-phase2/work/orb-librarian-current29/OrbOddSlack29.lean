import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PrimeOrb.Current29
open Finset

/-- Four copies at each odd slack starting at three. The slack-one level
belongs to the two separate groups and is excluded here. -/
theorem odd_slack_exact (M : ℕ) :
    4 * (∑ m ∈ Icc 1 M, ((2:ℝ)⁻¹)^(1+2*m)) =
      (2/3:ℝ) * (1 - ((2:ℝ)⁻¹)^(2*M)) := by
  induction M with
  | zero => simp [Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1)]
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ M+1), mul_add, ih,
      show 1+2*(M+1) = 2*M+3 by omega, show 2*(M+1) = 2*M+2 by omega,
      pow_add _ (2*M) 3, pow_add _ (2*M) 2]
    ring

theorem odd_slack (M : ℕ) :
    4 * (∑ m ∈ Icc 1 M, ((2:ℝ)⁻¹)^(1+2*m)) < (2/3:ℝ) := by
  rw [odd_slack_exact]
  linarith only [show (0:ℝ) < ((2:ℝ)⁻¹)^(2*M) by positivity]

/-- In the exceptional bins the extra level has slack at least four for w ≥ 9. -/
theorem odd_slack_extra (M w : ℕ) (hw : 9 ≤ w) :
    4 * (∑ m ∈ Icc 1 M, ((2:ℝ)⁻¹)^(1+2*m)) +
      4 * ((2:ℝ)⁻¹)^((w-1)/2) < (11/12:ℝ) := by
  have h : ((2:ℝ)⁻¹)^((w-1)/2) ≤ ((2:ℝ)⁻¹)^4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at h
  linarith only [odd_slack M, h]

/-- At w = 5 the ordinary tail is empty. The two exceptional charges per
bin at slack two contribute one half in total. -/
theorem odd_slack_five :
    4 * (∑ m ∈ Icc 1 (0:ℕ), ((2:ℝ)⁻¹)^(1+2*m)) +
      2 * ((2:ℝ)⁻¹)^2 = (1/2:ℝ) := by
  rw [odd_slack_exact]
  norm_num

/-- Unnormalized axis counts. A nonempty tail needs 1+2*M ≤ U to prevent
truncation in the last exponent. The empty sum applies to every axis. -/
theorem odd_slack_axis_exact (U M : ℕ) (h : M = 0 ∨ 1+2*M ≤ U) :
    3 * (4 * ∑ m ∈ Icc 1 M, (2:ℕ)^(U-(1+2*m))) +
      2 * 2^(U-2*M) = 2 * 2^U := by
  induction M with
  | zero => simp [Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1)]
  | succ M ih =>
    have prev := ih (by omega)
    let e := U-(1+2*(M+1))
    have h1 : U-2*M = e+3 := by unfold e; omega
    have h2 : U-2*(M+1) = e+1 := by unfold e; omega
    rw [h1, pow_add (2:ℕ) e 3, show (2:ℕ)^3 = 8 by decide] at prev
    rw [sum_Icc_succ_top (by omega : 1 ≤ M+1), h2, pow_add (2:ℕ) e 1, pow_one]
    change 3 * (4 * ((∑ m ∈ Icc 1 M, (2:ℕ)^(U-(1+2*m))) + 2^e)) +
      2 * (2^e * 2) = 2 * 2^U
    omega

theorem odd_slack_axis (U M : ℕ) (h : M = 0 ∨ 1+2*M ≤ U) :
    3 * (4 * ∑ m ∈ Icc 1 M, (2:ℕ)^(U-(1+2*m))) < 2 * 2^U := by
  have := odd_slack_axis_exact U M h
  have hp : 0 < (2:ℕ)^(U-2*M) := by positivity
  omega

#print axioms odd_slack_exact
#print axioms odd_slack
#print axioms odd_slack_extra
#print axioms odd_slack_five
#print axioms odd_slack_axis_exact
#print axioms odd_slack_axis
end PrimeOrb.Current29
