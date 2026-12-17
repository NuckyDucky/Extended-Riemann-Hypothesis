import LiuEntireField
import ExtendedRiemannHypothesis

/-! The original, unmodified all-number-field target. -/
namespace FieldTarget.PaintBlock
open Filter MeasureTheory

theorem statement_iff_fixed_order :
    _root_.ExtendedRiemannHypothesis.Statement ↔
      ∀ (K : Type) [Field K] [NumberField K], fixedOrder K := by
  constructor
  · intro h K _ _
    exact (field_iff_aligned K).mp ((entire_iff_field K).mp (h K))
  · intro h K _ _
    exact (entire_iff_field K).mpr ((field_iff_aligned K).mpr (h K))

theorem statement_iff_area :
    _root_.ExtendedRiemannHypothesis.Statement ↔
      ∀ (K : Type) [Field K] [NumberField K], ∀ N : ℕ, ∃ n ≥ N, ∃ C : ℝ, (N:ℝ)+1 ≤ C ∧
        ∃ᶠ j : ℕ in atTop,
          volume (misaligned K n C j) ≤ ENNReal.ofReal (Real.pi/(16*C^2)) := by
  rw [statement_iff_fixed_order]
  exact ⟨fun h K _ _ => (fixed_order_iff_area K).mp (h K),
    fun h K _ _ => (fixed_order_iff_area K).mpr (h K)⟩

end FieldTarget.PaintBlock

#print axioms FieldTarget.PaintBlock.statement_iff_fixed_order
#print axioms FieldTarget.PaintBlock.statement_iff_area
