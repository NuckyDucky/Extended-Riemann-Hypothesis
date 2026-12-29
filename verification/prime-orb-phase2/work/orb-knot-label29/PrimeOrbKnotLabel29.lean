import CylinderPrimePairArithmetic

/-! Explicit cylinder labels for the cubic of discriminant −23.
The 47 and 59 evaluations also occur in PrimeHorn.PrimePair.strict_saving_47_59. -/
namespace PrimeOrb.Knot
open FieldTarget PrimeHorn PrimeHorn.CylinderAudit
open SuperZetaResearch.LiuComparison
set_option maxRecDepth 4500
set_option maxHeartbeats 1200000

theorem prime_label (P : PlaceChoices) {p : ℕ} (hp : p.Prime) (hne : p ≠ 23) :
    signedPrimeCoefficient P p = 1 - (cubicRootCount p : ℝ) := by
  rw [signedPrimeCoefficient, ite_eq_left ⟨hp,hne⟩,
      painted_trace_eq_displayed_roots_sub_one P hp hne]
  ring

theorem label29 (P : PlaceChoices) : signedPrimeCoefficient P 29 = 1 := by
  rw [prime_label P (by decide +kernel) (by decide),
    show cubicRootCount 29 = 0 by decide +kernel]
  norm_num

theorem label31 (P : PlaceChoices) : signedPrimeCoefficient P 31 = 1 := by
  rw [prime_label P (by decide +kernel) (by decide),
    show cubicRootCount 31 = 0 by decide +kernel]
  norm_num

theorem label47 (P : PlaceChoices) : signedPrimeCoefficient P 47 = 1 := by
  rw [prime_label P (by decide +kernel) (by decide),
    show cubicRootCount 47 = 0 by decide +kernel]
  norm_num

theorem label59 (P : PlaceChoices) : signedPrimeCoefficient P 59 = -2 := by
  rw [prime_label P (by decide +kernel) (by decide),
    show cubicRootCount 59 = 3 by decide +kernel]
  norm_num

theorem label71 (P : PlaceChoices) : signedPrimeCoefficient P 71 = 1 := by
  rw [prime_label P (by decide +kernel) (by decide),
    show cubicRootCount 71 = 0 by decide +kernel]
  norm_num

theorem label73 (P : PlaceChoices) : signedPrimeCoefficient P 73 = 1 := by
  rw [prime_label P (by decide +kernel) (by decide),
    show cubicRootCount 73 = 0 by decide +kernel]
  norm_num

theorem weights (P : PlaceChoices) :
    discriminant23PrimeLogWeight 47 = Real.log 47 ∧
    discriminant23PrimeLogWeight 59 = -2 * Real.log 59 ∧
    discriminant23PrimeLogWeight 71 = Real.log 71 := by
  rw [← signedPrimeCoefficient_mul_log P 47, ← signedPrimeCoefficient_mul_log P 59,
    ← signedPrimeCoefficient_mul_log P 71,label47,label59,label71]
  norm_num

end PrimeOrb.Knot
#print axioms PrimeOrb.Knot.label29
#print axioms PrimeOrb.Knot.label31
#print axioms PrimeOrb.Knot.label47
#print axioms PrimeOrb.Knot.label59
#print axioms PrimeOrb.Knot.label71
#print axioms PrimeOrb.Knot.label73
#print axioms PrimeOrb.Knot.weights

