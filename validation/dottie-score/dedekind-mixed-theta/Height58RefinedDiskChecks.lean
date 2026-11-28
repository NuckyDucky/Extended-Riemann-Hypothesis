import Height58RefinedDiskData

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem height58_base_weight_bound :
    gaussianPolynomialL1Bound height58BaseWeight (63 / 256) ≤ 3 * 10 ^ 36 := by
  decide +kernel

theorem height58_character_weight_bound :
    gaussianPolynomialL1Bound height58CharacterWeight (63 / 256) ≤ 3 * 10 ^ 39 := by
  decide +kernel

theorem height58_base_residual_bound :
    gaussianPolynomialL1Bound
      (gaussianPolynomialShiftedProduct height58BaseWeight height58BaseModelNumerator
        (16 * height58RefinedTaylorDenominator)) (63 / 256) ≤
      ((16 * height58RefinedTaylorDenominator : ℕ) : ℚ) * (1 / 20000) := by
  decide +kernel

theorem height58_character_residual_bound :
    gaussianPolynomialL1Bound
      (gaussianPolynomialShiftedProduct height58CharacterWeight (height58RefinedTaylorNumerators false)
        height58RefinedTaylorDenominator) (63 / 256) ≤
      (height58RefinedTaylorDenominator : ℚ) * (1 / 20000) := by
  decide +kernel

#print axioms height58_base_weight_bound
#print axioms height58_character_weight_bound
#print axioms height58_base_residual_bound
#print axioms height58_character_residual_bound

end FieldTarget
