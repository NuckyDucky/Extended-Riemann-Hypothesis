import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace PrimeOrb.PairEnergy
open Finset

/-- Each unordered pair of distinct indices enters once, including when products collide. -/
def pairSum (S : Finset ℕ) (R : ℕ → ℝ) : ℝ :=
  ∑ p ∈ S, ∑ q ∈ S with q < p, R (p * q)

theorem square_expand (S : Finset ℕ) (b : ℕ → ℝ) :
    (∑ p ∈ S, b p)^2 = (∑ p ∈ S, (b p)^2) +
      ∑ p ∈ S, ∑ q ∈ S with q < p, 2 * b p * b q := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S h ih =>
    have ha : a ∉ S := fun e => lt_irrefl _ (h a e)
    have top : (insert a S).filter (fun q => q < a) = S := by
      rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem h]
    have old : (∑ p ∈ S, ∑ q ∈ insert a S with q < p, 2 * b p * b q) =
        ∑ p ∈ S, ∑ q ∈ S with q < p, 2 * b p * b q := by
      refine sum_congr rfl fun p hp => ?_
      rw [filter_insert, ite_eq_right (not_lt_of_ge (h p hp).le)]
    rw [sum_insert ha, sum_insert ha, sum_insert ha, top, old, ← mul_sum,
      add_sq, ih]
    ring

theorem pure (S : Finset ℕ) (b R₀ : ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ q ∈ S, q < p → R₀ (p * q) = 2 * b p * b q) :
    pairSum S R₀ + (∑ p ∈ S, (b p)^2) = (∑ p ∈ S, b p)^2 := by
  rw [square_expand, add_comm]
  congr 1
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  exact hr p hp q (mem_filter.mp hq).1 (mem_filter.mp hq).2

theorem twisted (S : Finset ℕ) (b χ R : ℕ → ℝ)
    (hc : ∀ p ∈ S, (χ p)^2 = 1)
    (hr : ∀ p ∈ S, ∀ q ∈ S, q < p → R (p * q) = b p * b q * (1 + χ p * χ q)) :
    2 * (pairSum S R + ∑ p ∈ S, (b p)^2) =
      (∑ p ∈ S, b p)^2 + (∑ p ∈ S, b p * χ p)^2 := by
  have hd : (∑ p ∈ S, (b p * χ p)^2) = ∑ p ∈ S, (b p)^2 := by
    refine sum_congr rfl fun p hp => ?_
    rw [mul_pow, hc p hp, mul_one]
  have hoff : 2 * pairSum S R =
      (∑ p ∈ S, ∑ q ∈ S with q < p, 2 * b p * b q) +
      ∑ p ∈ S, ∑ q ∈ S with q < p, 2 * (b p * χ p) * (b q * χ q) := by
    unfold pairSum
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    rw [hr p hp q (mem_filter.mp hq).1 (mem_filter.mp hq).2]
    ring
  rw [square_expand S b, square_expand S (fun p => b p * χ p), hd, mul_add, hoff]
  ring

theorem ordinary_le (S : Finset ℕ) (b χ R : ℕ → ℝ)
    (hc : ∀ p ∈ S, (χ p)^2 = 1)
    (hr : ∀ p ∈ S, ∀ q ∈ S, q < p → R (p * q) = b p * b q * (1 + χ p * χ q)) :
    (∑ p ∈ S, b p)^2 ≤ 2 * (pairSum S R + ∑ p ∈ S, (b p)^2) := by
  rw [twisted S b χ R hc hr]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Summing over indices preserves repeated and overlapping windows. -/
theorem windows {ι : Type*} (M : Finset ι) (S : ι → Finset ℕ) (b χ R : ℕ → ℝ)
    (hc : ∀ m ∈ M, ∀ p ∈ S m, (χ p)^2 = 1)
    (hr : ∀ m ∈ M, ∀ p ∈ S m, ∀ q ∈ S m, q < p →
      R (p * q) = b p * b q * (1 + χ p * χ q)) :
    2 * ((∑ m ∈ M, pairSum (S m) R) + ∑ m ∈ M, ∑ p ∈ S m, (b p)^2) =
      (∑ m ∈ M, (∑ p ∈ S m, b p)^2) + ∑ m ∈ M, (∑ p ∈ S m, b p * χ p)^2 := by
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun m hm => twisted (S m) b χ R (hc m hm) (hr m hm)

theorem windows_le {ι : Type*} (M : Finset ι) (S : ι → Finset ℕ) (b χ R : ℕ → ℝ)
    (hc : ∀ m ∈ M, ∀ p ∈ S m, (χ p)^2 = 1)
    (hr : ∀ m ∈ M, ∀ p ∈ S m, ∀ q ∈ S m, q < p →
      R (p * q) = b p * b q * (1 + χ p * χ q)) :
    (∑ m ∈ M, (∑ p ∈ S m, b p)^2) ≤
      2 * ((∑ m ∈ M, pairSum (S m) R) + ∑ m ∈ M, ∑ p ∈ S m, (b p)^2) := by
  rw [windows M S b χ R hc hr]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem pure_windows {ι : Type*} (M : Finset ι) (S : ι → Finset ℕ) (b R₀ : ℕ → ℝ)
    (hr : ∀ m ∈ M, ∀ p ∈ S m, ∀ q ∈ S m, q < p → R₀ (p * q) = 2 * b p * b q) :
    (∑ m ∈ M, pairSum (S m) R₀) + (∑ m ∈ M, ∑ p ∈ S m, (b p)^2) =
      ∑ m ∈ M, (∑ p ∈ S m, b p)^2 := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun m hm => pure (S m) b R₀ (hr m hm)

#print axioms square_expand
#print axioms pure
#print axioms twisted
#print axioms ordinary_le
#print axioms windows
#print axioms windows_le
#print axioms pure_windows

end PrimeOrb.PairEnergy
