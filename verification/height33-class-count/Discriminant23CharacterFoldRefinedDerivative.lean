import Discriminant23CharacterFoldRefinedValue

namespace FieldTarget

private theorem class_refined_quadrature_differentiable (b : ℝ) (N : ℕ) (L : ℝ) (P : ℕ) :
    Differentiable ℂ (fun w ↦ discriminant23ClassCombinationRefinedQuadrature b w N L P) := by
  unfold discriminant23ClassCombinationRefinedQuadrature rationalCompositeRule rationalPanelRule
    discriminant23ClassCombinationIntegrand
  fun_prop

/-- Cauchy's estimate on a radius-1/8 circle converts the certified value
error on the full strip into a derivative error on its right-hand substrip. -/
theorem discriminant23_characterFold_refined_derivative_through_fifty_eight {w : ℂ}
    (hlo : 1 / 2 ≤ w.re) (hhi : w.re ≤ 7 / 8) (ht : |w.im| ≤ 58) :
    ‖deriv discriminant23CharacterFold w -
      deriv (fun z ↦ 2 * discriminant23ClassCombinationRefinedQuadrature (-1) z 128 5 128) w‖
      ≤ 16 / 10 ^ 48 := by
  let Q : ℂ → ℂ := fun z ↦ 2 * discriminant23ClassCombinationRefinedQuadrature (-1) z 128 5 128
  have hQ : Differentiable ℂ Q := by
    exact (class_refined_quadrature_differentiable (-1) 128 5 128).const_mul 2
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 8) (discriminant23CharacterFold_differentiable.sub hQ).diffContOnCl
    (C := 2 / 10 ^ 48) (c := w) (by
      intro z hz
      have hdist := Metric.mem_sphere.mp hz
      rw [dist_eq_norm] at hdist
      have hre := (Complex.abs_re_le_norm (z-w)).trans_eq hdist
      have him := (Complex.abs_im_le_norm (z-w)).trans_eq hdist
      rw [Complex.sub_re] at hre
      rw [Complex.sub_im] at him
      apply discriminant23_characterFold_refined_value_through_fifty_nine
      · linarith only [(abs_le.mp hre).1, hlo]
      · linarith only [(abs_le.mp hre).2, hhi]
      · exact abs_le.mpr ⟨by linarith only [(abs_le.mp him).1, (abs_le.mp ht).1],
          by linarith only [(abs_le.mp him).2, (abs_le.mp ht).2]⟩)
  change ‖deriv (discriminant23CharacterFold - Q) w‖ ≤ _ at hC
  rw [deriv_sub discriminant23CharacterFold_differentiable.differentiableAt hQ.differentiableAt] at hC
  exact hC.trans (by norm_num)

end FieldTarget

#print axioms FieldTarget.discriminant23_characterFold_refined_derivative_through_fifty_eight
