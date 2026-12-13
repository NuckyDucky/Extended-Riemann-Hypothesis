import Discriminant23CharacterFoldRefinedValue

namespace FieldTarget

private theorem centered_polynomial_deriv (a : ℕ → ℂ) (w : ℂ) :
    deriv (fun z ↦ 2 * ∑ k ∈ Finset.range 64, a k * (z - w) ^ k) w = 2 * a 1 := by
  have hTerm (k : ℕ) : HasDerivAt (fun z ↦ a k * (z-w)^k)
      (if k = 1 then a 1 else 0) w := by
    have h := (((hasDerivAt_id w).sub_const w).fun_pow k).const_mul (a k)
    rcases k with _ | k
    · simpa using h
    · rcases k with _ | k
      · simpa using h
      · simpa using h
  have hSum := (HasDerivAt.fun_sum (u := Finset.range 64) (fun k _ ↦ hTerm k)).const_mul (2 : ℂ)
  simpa using hSum.deriv

/-- At arbitrary height the first coefficient of the height-scaled panel
polynomial approximates the actual fold derivative at its center.
The panel count is fixed on the entire Cauchy circle. -/
theorem discriminant23_characterFold_exact_panel_derivative_at_any_height {w : ℂ}
    (hlo : 1 / 8 ≤ w.re) (hhi : w.re ≤ 7 / 8) :
    ‖deriv discriminant23CharacterFold w -
      2 * discriminant23ClassCombinationExactPanelTaylorCoeff (-1) 200 5
        (discriminant23ExactPanelCount (|w.im| + 1)) w 1‖ ≤ 16 / 10 ^ 77 := by
  let T := |w.im| + 1
  let a := discriminant23ClassCombinationExactPanelTaylorCoeff (-1) 200 5
    (discriminant23ExactPanelCount T) w
  let P : ℂ → ℂ := fun z ↦ 2 * ∑ k ∈ Finset.range 64, a k * (z - w)^k
  have hP : Differentiable ℂ P := by unfold P; fun_prop
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 8) (discriminant23CharacterFold_differentiable.sub hP).diffContOnCl
    (C := 2 / 10 ^ 77) (c := w) (by
      intro z hz
      have hd := Metric.mem_sphere.mp hz
      rw [dist_eq_norm] at hd
      have hre := (Complex.abs_re_le_norm (z-w)).trans_eq hd
      have him := (Complex.abs_im_le_norm (z-w)).trans_eq hd
      rw [Complex.sub_re] at hre
      rw [Complex.sub_im] at him
      have hzw : w+(z-w) = z := by ring
      have hzlo : 0 ≤ z.re := by linarith only [hlo, (abs_le.mp hre).1]
      have hzhi : z.re ≤ 1 := by linarith only [hhi, (abs_le.mp hre).2]
      have hzt : |z.im| ≤ T := by
        unfold T
        calc |z.im| = |(z.im - w.im) + w.im| := by rw [sub_add_cancel]
             _ ≤ |z.im-w.im| + |w.im| := abs_add_le _ _
             _ ≤ _ := by linarith only [him]
      have h := discriminant23_characterFold_exact_panel_value_at_any_height
        (c := w) (d := z-w) (T := T) (by linarith only [hlo]) (by linarith only [hhi])
        (by rwa [hzw]) (by rwa [hzw]) (by rwa [hzw]) (by rw [hd]; norm_num)
      rw [hzw] at h
      exact h)
  change ‖deriv (discriminant23CharacterFold - P) w‖ ≤ _ at hC
  rw [deriv_sub discriminant23CharacterFold_differentiable.differentiableAt hP.differentiableAt] at hC
  have hD : deriv P w = 2 * a 1 := centered_polynomial_deriv a w
  rw [hD] at hC
  exact hC.trans (by norm_num)

end FieldTarget

#print axioms FieldTarget.discriminant23_characterFold_exact_panel_derivative_at_any_height
