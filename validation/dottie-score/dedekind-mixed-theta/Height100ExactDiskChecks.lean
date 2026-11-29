import Height100ExactDiskData

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem height100_base_weight_bound :
    gaussianPolynomialL1Bound height100BaseWeight (63 / 256) ≤ 3 * 10 ^ 63 := by
  decide +kernel

theorem height100_character_weight_bound :
    gaussianPolynomialL1Bound height100CharacterWeight (63 / 256) ≤ 2 * 10 ^ 68 := by
  decide +kernel

theorem height100_base_residual_bound :
    gaussianPolynomialL1Bound
      (gaussianPolynomialShiftedProduct height100BaseWeight height100BaseModelNumerator
        (16 * height100TaylorDenominator)) (63 / 256) ≤
      ((16 * height100TaylorDenominator : ℕ) : ℚ) * (1 / 10 ^ 8) := by
  decide +kernel

theorem height100_character_residual_bound :
    gaussianPolynomialL1Bound
      (gaussianPolynomialShiftedProduct height100CharacterWeight (height100TaylorNumerators false)
        height100TaylorDenominator) (63 / 256) ≤
      (height100TaylorDenominator : ℚ) * (1 / 10 ^ 8) := by
  decide +kernel

theorem height100_base_weight_bound_wide :
    gaussianPolynomialL1Bound height100BaseWeight (3 / 8) ≤ 5 * 10 ^ 63 := by
  decide +kernel

theorem height100_character_weight_bound_wide :
    gaussianPolynomialL1Bound height100CharacterWeight (3 / 8) ≤ 115 * 10 ^ 67 := by
  decide +kernel

theorem height100_base_residual_bound_wide :
    gaussianPolynomialL1Bound
      (gaussianPolynomialShiftedProduct height100BaseWeight height100BaseModelNumerator
        (16 * height100TaylorDenominator)) (3 / 8) ≤
      ((16 * height100TaylorDenominator : ℕ) : ℚ) * (1 / 10 ^ 7) := by
  decide +kernel

theorem height100_character_residual_bound_wide :
    gaussianPolynomialL1Bound
      (gaussianPolynomialShiftedProduct height100CharacterWeight (height100TaylorNumerators false)
        height100TaylorDenominator) (3 / 8) ≤
      (height100TaylorDenominator : ℚ) * (2 / 5) := by
  decide +kernel

#print axioms height100_base_weight_bound
#print axioms height100_character_weight_bound
#print axioms height100_base_residual_bound
#print axioms height100_character_residual_bound
#print axioms height100_base_weight_bound_wide
#print axioms height100_character_weight_bound_wide
#print axioms height100_base_residual_bound_wide
#print axioms height100_character_residual_bound_wide

end FieldTarget
