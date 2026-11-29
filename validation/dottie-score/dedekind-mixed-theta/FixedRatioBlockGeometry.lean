import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace FieldTarget

/-- A cofinal family of blocks with fixed endpoint ratio greater than four
eventually contains an interior interval of any prescribed length. -/
theorem fixedRatioBlockFits {κ L U₀ : ℝ} (hκ : 4 < κ) :
    ∃ U₁ : ℝ, ∀ U : ℝ, U₁ ≤ U →
      1 ≤ U ∧ U₀ ≤ U ∧ 4 * U ≤ κ * U ∧ 2 * U + L ≤ κ * U / 2 := by
  refine ⟨max (max U₀ 1) (2 * L / (κ - 4)), ?_⟩
  intro U hU
  have hbase := (le_max_left (max U₀ 1) (2 * L / (κ - 4))).trans hU
  have hOne := (le_max_right U₀ (1 : ℝ)).trans hbase
  have hStart := (le_max_left U₀ (1 : ℝ)).trans hbase
  have hThreshold := (le_max_right (max U₀ 1) (2 * L / (κ - 4))).trans hU
  have hWidth := (div_le_iff₀ (sub_pos.mpr hκ)).mp hThreshold
  have hRatio : 4 * U ≤ κ * U :=
    mul_le_mul_of_nonneg_right hκ.le ((by norm_num : (0 : ℝ) ≤ 1).trans hOne)
  exact ⟨hOne, hStart, hRatio, by nlinarith only [hWidth]⟩

#print axioms fixedRatioBlockFits

end FieldTarget
