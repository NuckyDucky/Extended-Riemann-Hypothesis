import RecursivePaint
import Mathlib

/-! Exact truncation of formal marks and a separate estimate for a real recurrence. -/
namespace GreenGeometric
open Finset Filter RecursivePaint

theorem nilpotent_inverse {R : Type*} [Ring R] {w : R} {N : ℕ} (hw : w^N = 0) :
    (1-w) * (∑ k ∈ range N, w^k) = 1 ∧ (∑ k ∈ range N, w^k) * (1-w) = 1 := by
  constructor
  · rw [← neg_sub w 1, neg_mul, mul_geom_sum, hw, zero_sub, neg_neg]
  · rw [geom_sum_mul_neg, hw, sub_zero]

theorem mark_inverse {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : Type) [Ring R] [Nontrivial R] (d : ι → ℕ) (i : ι) :
    let w : Paint d R := mark d i
    (1-w) * (∑ k ∈ range (d i+2), w^k) = 1 ∧
      (∑ k ∈ range (d i+2), w^k) * (1-w) = 1 :=
  nilpotent_inverse ((exact_order (R := R) d i (d i+2)).mpr le_rfl)

theorem unroll {r : ℝ} (v e : ℕ → ℝ) (step : ∀ k, v (k+1) = r * v k + e k) (n : ℕ) :
    v n = r^n * v 0 + ∑ k ∈ range n, r^(n-1-k) * e k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step, ih, mul_add, mul_sum, sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, one_mul, ← add_assoc, pow_succ', mul_assoc]
    congr 2
    refine sum_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    rw [← mul_assoc, ← pow_succ', show n-1-k+1 = n-k by omega]

theorem finite_envelope {r B : ℝ} (v e : ℕ → ℝ) (hr : 0 ≤ r)
    (step : ∀ k, v (k+1) = r * v k + e k) (bound : ∀ k, |e k| ≤ B) (n : ℕ) :
    |v n| ≤ r^n * |v 0| + B * ∑ k ∈ range n, r^k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hr]
    refine (add_le_add (mul_le_mul_of_nonneg_left ih hr) (bound n)).trans_eq ?_
    rw [geom_sum_succ, pow_succ]
    ring

theorem envelope {r B : ℝ} (v e : ℕ → ℝ) (hr : 0 ≤ r) (hlt : r < 1)
    (step : ∀ k, v (k+1) = r * v k + e k) (bound : ∀ k, |e k| ≤ B) (n : ℕ) :
    |v n| ≤ r^n * |v 0| + B/(1-r) := by
  refine (finite_envelope v e hr step bound n).trans (add_le_add_right ?_ _)
  rw [le_div_iff₀ (sub_pos.mpr hlt), mul_assoc, geom_sum_mul_neg]
  have hB := (abs_nonneg _).trans (bound 0)
  exact mul_le_of_le_one_right hB (sub_le_self _ (pow_nonneg hr n))

theorem cutoff {r ε : ℝ} (M : ℝ) (hr : 0 ≤ r) (hlt : r < 1) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ r^N * M ≤ ε := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hlt).mul_const M
  rw [zero_mul] at h
  exact ((eventually_ge_atTop 2).and (h.eventually (ge_mem_nhds hε))).exists

#print axioms nilpotent_inverse
#print axioms mark_inverse
#print axioms unroll
#print axioms finite_envelope
#print axioms envelope
#print axioms cutoff
end GreenGeometric
