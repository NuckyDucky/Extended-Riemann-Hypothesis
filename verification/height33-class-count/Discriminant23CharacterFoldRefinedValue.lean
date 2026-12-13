import Discriminant23ClassMellinRefined
import Discriminant23ClassMellinExactPanel

namespace FieldTarget

open private character_fold_eq_dottie from DedekindDiscriminant23DottieReading

/-- The fold used by the zero count has twice the signed class reading at the same input. -/
theorem discriminant23_characterFold_eq_twice_signed_class (w : ℂ) :
    discriminant23CharacterFold w = 2 * discriminant23ClassCombinationReading (-1) w := by
  rw [discriminant23_classCombinationReading_neg_one, character_fold_eq_dottie]

private theorem norm_two_readings_sub (a b : ℂ) : ‖2 * a - 2 * b‖ = 2 * ‖a - b‖ := by
  rw [← mul_sub, norm_mul]
  norm_num

/-- The 128-panel value rule costs at most 2 * 10^-48 in the zero count's normalization. -/
theorem discriminant23_characterFold_refined_value_through_fifty_nine {w : ℂ}
    (hlo : 0 ≤ w.re) (hhi : w.re ≤ 1) (ht : |w.im| ≤ 59) :
    ‖discriminant23CharacterFold w -
      2 * discriminant23ClassCombinationRefinedQuadrature (-1) w 128 5 128‖ ≤ 2 / 10 ^ 48 := by
  rw [discriminant23_characterFold_eq_twice_signed_class, norm_two_readings_sub]
  have h := discriminant23_classCombination_refined_quadrature_error_height59
    (b := -1) (by norm_num) hlo hhi ht
  linarith only [h]

/-- Apply the height-scaled exact-panel Taylor rule to the actual fold on one closed disk. -/
theorem discriminant23_characterFold_exact_panel_value_at_any_height {T : ℝ} {c d : ℂ}
    (hc₀ : 0 ≤ c.re) (hc₁ : c.re ≤ 1) (hw₀ : 0 ≤ (c + d).re) (hw₁ : (c + d).re ≤ 1)
    (hT : |(c + d).im| ≤ T) (hd : ‖d‖ ≤ 63 / 256) :
    ‖discriminant23CharacterFold (c + d) -
      2 * (∑ k ∈ Finset.range 64, discriminant23ClassCombinationExactPanelTaylorCoeff
        (-1) 200 5 (discriminant23ExactPanelCount T) c k * d ^ k)‖ ≤ 2 / 10 ^ 77 := by
  rw [discriminant23_characterFold_eq_twice_signed_class, norm_two_readings_sub]
  have h := discriminant23_classCombination_exact_panel_taylor_error_at_any_height
    (b := -1) (by norm_num) hc₀ hc₁ hw₀ hw₁ hT hd
  linarith only [h]

end FieldTarget

#print axioms FieldTarget.discriminant23_characterFold_eq_twice_signed_class
#print axioms FieldTarget.discriminant23_characterFold_refined_value_through_fifty_nine
#print axioms FieldTarget.discriminant23_characterFold_exact_panel_value_at_any_height
