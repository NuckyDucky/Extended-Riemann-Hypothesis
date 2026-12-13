import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace FieldTarget.OrbitWindow
open Finset Real

/-- The prime interval and a cardinal bound that keeps the lower endpoint. -/
theorem interval {L U : ℝ} (hl : 0 < L) (hu : 0 < U) :
    ∃ P : Finset Nat.Primes, (P.card:ℝ) ≤ U ∧ P.card ≤ ⌊U⌋₊ + 1 - ⌈L⌉₊ ∧
      ∀ p : Nat.Primes, p ∈ P ↔ L ≤ p.val ∧ p.val ≤ U := by
  let S := Icc ⌈L⌉₊ ⌊U⌋₊
  let P : Finset Nat.Primes := S.subtype Nat.Prime
  have h : P.card ≤ ⌊U⌋₊ + 1 - ⌈L⌉₊ := by
    change (S.subtype Nat.Prime).card ≤ _
    rw [card_subtype]
    exact (card_filter_le _ _).trans_eq (Nat.card_Icc _ _)
  have h₀ : P.card ≤ ⌊U⌋₊ := by have := Nat.ceil_pos.mpr hl; omega
  refine ⟨P,(Nat.cast_le.mpr h₀).trans (Nat.floor_le hu.le),h,fun p => ?_⟩
  change (show Subtype Nat.Prime from p) ∈ S.subtype Nat.Prime ↔ _
  rw [mem_subtype,mem_Icc,Nat.ceil_le,Nat.le_floor_iff hu.le]

/-- The true logarithmic support reaches only three halves of the log radius. -/
theorem support {v X b t : ℝ} (hv : 0 < v) (hX : 0 < X) (hb : 1 < b)
    (ht : |t| ≤ log b) (h : |log v - log X + t| ≤ log b / 2) :
    |log v - log X| ≤ 3/2 * log b ∧ X/b^2 ≤ v ∧ v ≤ X*b^2 := by
  have h0 := zero_lt_one.trans hb
  have hr := log_pos hb
  have ha : |log v - log X| ≤ 3/2 * log b := by
    have h' := abs_add_le (log v - log X + t) (-t)
    rw [← sub_eq_add_neg,add_sub_cancel_right,abs_neg] at h'
    linarith
  refine ⟨ha,?_,?_⟩
  · rw [← log_le_log_iff (by positivity) hv, log_div hX.ne' (by positivity),log_pow]
    push_cast
    linarith [(abs_le.mp ha).1]
  · rw [← log_le_log_iff hv (by positivity), log_mul hX.ne' (by positivity),log_pow]
    push_cast
    linarith [(abs_le.mp ha).2]

end FieldTarget.OrbitWindow

#print axioms FieldTarget.OrbitWindow.interval
#print axioms FieldTarget.OrbitWindow.support
