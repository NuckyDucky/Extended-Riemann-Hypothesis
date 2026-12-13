import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FieldTarget.OrbitPeriods

/-- Full periods in the symmetric window pair up under k ↦ -k - 1.
If m is the number on the positive side, the indices run from -m to m - 1. -/
theorem choose {B R : ℝ} (hB : 0 < B) (hR : 4 * B ≤ R) :
    ∃ K : Finset ℤ, K.Nonempty ∧ (K.card : ℝ) ≤ 2 * R / B ∧
      ∀ k : ℤ, k ∈ K ↔ -R ≤ (k : ℝ) * B ∧ (k : ℝ) * B + B ≤ R := by
  let m : ℤ := ⌊R / B⌋
  have hm : 1 ≤ m := by
    unfold m
    rw [Int.le_floor, le_div_iff₀ hB]
    push_cast
    linarith
  refine ⟨Finset.Ico (-m) m, ⟨0, Finset.mem_Ico.mpr (by omega)⟩, ?_, ?_⟩
  · have hc := congrArg (fun z : ℤ => (z : ℝ))
      (Int.card_Ico_of_le (-m) m (by omega))
    push_cast at hc
    have hfloor : (m : ℝ) ≤ R / B := Int.floor_le _
    rw [hc, mul_div_assoc]
    linarith
  · intro k
    have hl : -m ≤ k ↔ -k ≤ m := by omega
    have hu : k < m ↔ k + 1 ≤ m := by omega
    rw [Finset.mem_Ico, hl, hu]
    unfold m
    rw [Int.le_floor, Int.le_floor, le_div_iff₀ hB, le_div_iff₀ hB]
    push_cast
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- Count all endpoint events directly in terms of period and sample bounds. -/
theorem event_bound {N n k : ℕ} {B R U : ℝ}
    (hB : 0 < B) (hR : 0 ≤ R) (hK : (k : ℝ) ≤ 2 * R / B) (hP : (n : ℝ) ≤ U) :
    ((2 * (N * k * n) + 1 : ℕ) : ℝ) ≤ 2 * ((N : ℝ) * (2 * R / B) * U) + 1 := by
  push_cast
  have h := mul_le_mul_of_nonneg_left hK (show 0 ≤ (N : ℝ) by positivity)
  have he := mul_le_mul h hP (Nat.cast_nonneg n) (by positivity)
  linarith only [he]

end FieldTarget.OrbitPeriods

#print axioms FieldTarget.OrbitPeriods.choose
#print axioms FieldTarget.OrbitPeriods.event_bound
