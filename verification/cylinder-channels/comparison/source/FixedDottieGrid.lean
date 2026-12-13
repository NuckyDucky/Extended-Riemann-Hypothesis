import FixedDottieMesh
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! # Explicit finite rectangles of the fixed Dottie array -/

namespace FieldTarget.FixedDottieMesh

open SuperZeta.StirlingCorrection Metric Finset

/-- The number of rows from zero through the row nearest H. -/
def rows (k H : ℕ) : ℕ := (128 * 32^k * H + 7) / 15 + 1

abbrev Address := (_k : ℕ) × ℕ

/-- Finite level and row indices. This set involves only natural arithmetic. -/
def grid (N H : ℕ) : Finset Address :=
  (range (N + 1)).sigma fun k => range (rows k H)

theorem mem_grid {a : Address} {N H : ℕ} :
    a ∈ grid N H ↔ a.1 ≤ N ∧ a.2 < rows a.1 H := by
  simp only [grid, mem_sigma, mem_range, Nat.lt_succ_iff]

theorem card_grid (N H : ℕ) :
    (grid N H).card = ∑ k ∈ range (N + 1), rows k H := by
  simp only [grid, card_sigma, card_range]

theorem card_example : (grid 1 1).card = 284 ∧ (grid 1 33).card = 9295 := by
  rw [card_grid, card_grid]
  norm_num [sum_range_succ, rows]

/-- Count to within one row per level, including both endpoint effects. -/
theorem work_bounds (N H : ℕ) :
    let work := 128 * 32^(N+1) * H
    work + 248 * (N+1) ≤ 465 * (grid N H).card + 128 * H ∧
      465 * (grid N H).card + 128 * H ≤ work + 682 * (N+1) := by
  dsimp only
  rw [card_grid]
  induction N with
  | zero => simp only [sum_range_succ, sum_range_zero, zero_add, rows, pow_zero, pow_one]; omega
  | succ n ih =>
    rw [sum_range_succ _ (n+1), pow_succ _ (n+1)]
    have hr : 128 * 32^(n+1) * H + 8 ≤ 15 * rows (n+1) H ∧
        15 * rows (n+1) H ≤ 128 * 32^(n+1) * H + 22 := by unfold rows; omega
    constructor <;> linarith only [ih.1, ih.2, hr.1, hr.2]

noncomputable section

def clearance (N : ℕ) : ℝ := 1 / (66 * (32:ℝ)^N)

theorem clearance_eq (N : ℕ) : clearance N = (64/33) * tick N := by
  rw [clearance, tick_eq]
  ring

theorem eventually_clear {x : ℝ} (hx : 0 < x) :
    ∃ n : ℕ, ∀ N ≥ n, clearance N ≤ x := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 66*x by positivity)
    (by norm_num : (1/32:ℝ) < 1)
  refine ⟨n, fun N hN => ?_⟩
  have h := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num) hN).trans hn.le
  rw [one_div_pow] at h
  rw [show clearance N = (1/(32:ℝ)^N)/66 by unfold clearance; ring]
  linarith only [h]

theorem row_bound {y : ℝ} {k j H : ℕ} (hy : y ≤ H)
    (hj : (j : ℝ) ≤ y / (15 * tick k) + 1/2) : j < rows k H := by
  have ht := tick_pos k
  have h := hj.trans (add_le_add_left (div_le_div_of_nonneg_right hy
    (show 0 ≤ 15 * tick k by positivity)) (1/2))
  rw [tick_eq, show (H:ℝ) / (15 * (1/(128 * (32:ℝ)^k))) =
      (128 * 32^k * H) / 15 by field_simp] at h
  have hcast : (30:ℝ)*j ≤ 2 * (128 * (32:ℝ)^k * H) + 15 := by linarith only [h]
  have hn : 30*j ≤ 2 * (128 * 32^k * H) + 15 := by exact_mod_cast hcast
  unfold rows
  omega

/-- Every point of this rectangle gets a disk selected from the same finite list. -/
theorem covers {w : ℂ} {N H : ℕ}
    (hlo : 1/2 + clearance N ≤ w.re) (hhi : w.re ≤ 1/2 + 16/33)
    (him : 0 ≤ w.im) (hH : w.im ≤ H) :
    ∃ a ∈ grid N H,
      dist w (dottieScaledRightCenter (height a.1 a.2) (5*a.1)) ^ 2 ≤ 960 * tick a.1 ^ 2 := by
  rw [clearance_eq] at hlo
  obtain ⟨k, hk, hx⟩ := select_level (x := w.re - 1/2) (N := N)
    (by linarith only [hlo]) (by linarith only [hhi])
  obtain ⟨j, hj, hy⟩ := select_row him k
  exact ⟨⟨k,j⟩, mem_grid.mpr ⟨hk, row_bound hH hj⟩, slack hx hy⟩

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.mem_grid
#print axioms FieldTarget.FixedDottieMesh.card_grid
#print axioms FieldTarget.FixedDottieMesh.card_example
#print axioms FieldTarget.FixedDottieMesh.work_bounds
#print axioms FieldTarget.FixedDottieMesh.clearance_eq
#print axioms FieldTarget.FixedDottieMesh.eventually_clear
#print axioms FieldTarget.FixedDottieMesh.row_bound
#print axioms FieldTarget.FixedDottieMesh.covers
