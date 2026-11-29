import RationalFoldedIntegerCoefficients
import Discriminant23RefinedCoefficientData

namespace FieldTarget

open Finset

private def refinedIntegerSample (b : ℤ) (p : ℕ × Fin 24) : FoldedIntegerSample :=
  let t := refinedPanelTrace p.1 p.2
  ⟨((t.expNode * (t.principal + b * t.other) : ℤ) : GaussianInt), t.phases.plus, t.phases.minus⟩

/-- The generic exact coefficient numerator reproduces the archived coefficient
for every order and integer combination of the two theta series. -/
theorem refinedCoefficientNumerator_eq_rationalFolded (b : ℤ) (k : ℕ) :
    refinedCoefficientNumerator b k =
      rationalFoldedIntegerCoefficientNumerator (10 ^ 80) 5 128
        gauss24RefinedPair (refinedIntegerSample b) k := by
  unfold refinedCoefficientNumerator rationalFoldedIntegerCoefficientNumerator
    rationalFoldedNodeIndices
  rw [Fin.sum_univ_eq_sum_range
    (fun p : ℕ ↦ ∑ i : Fin 24, refinedPanelCoefficientNumerator b p i k (refinedPanelTrace p i)),
    Finset.sum_product]
  refine Finset.sum_congr rfl (fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [refinedPanelCoefficientNumerator_eq_mul]
  have hNode : rationalFoldedIntegerNodeNumerator (10 ^ 80) 5 p
      (gauss24RefinedPair i).1 = refinedPanelNodeNumerator p i := by
    norm_num [rationalFoldedIntegerNodeNumerator, refinedPanelNodeNumerator, gauss24RefinedDenominator]
  simp only [rationalFoldedIntegerTerm, refinedIntegerSample, hNode, Rat.num_ofNat, Int.cast_mul]
  ring

theorem refinedCoefficientDenominator_eq_rationalFolded (k : ℕ) :
    refinedCoefficientDenominator k =
      rationalFoldedIntegerCoefficientDenominator (10 ^ 80) 5 128
        (refinedExpScale ^ 2) refinedExpScale k := by
  have hNode : rationalFoldedIntegerNodeDenominator (10 ^ 80) 5 128 =
      refinedPanelNodeDenominator := by
    rfl
  unfold rationalFoldedIntegerCoefficientDenominator
  dsimp only
  rw [hNode]
  change (2 * refinedPanelNodeDenominator) * (refinedPanelNodeDenominator ^ k * k.factorial) *
    refinedExpScale ^ 3 = _
  ring

#print axioms refinedCoefficientNumerator_eq_rationalFolded
#print axioms refinedCoefficientDenominator_eq_rationalFolded

end FieldTarget
