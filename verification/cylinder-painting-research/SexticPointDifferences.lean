import DedekindDiscriminant23CompletedProduct

namespace SexticPointDifferences

open FieldTarget MeasureTheory Set
open scoped BigOperators NumberField

noncomputable section

private def classKernelDifference (x : ℝ) : ℂ :=
  discriminant23ClassKernel 1 x - discriminant23ClassKernel discriminant23NormTwoClass x

private theorem fold_integral (w : ℂ) :
    IntegrableOn (fun x => discriminant23FoldWeight w x * classKernelDifference x) (Ioi 1) ∧
    discriminant23CharacterFold w =
      ∫ x : ℝ in Ioi 1, discriminant23FoldWeight w x * classKernelDifference x := by
  have hp := discriminant23_fold_integrable 1 w
  have hq := discriminant23_fold_integrable discriminant23NormTwoClass w
  constructor
  · exact (hp.sub hq).congr_fun (fun x _ => (mul_sub (discriminant23FoldWeight w x)
      (discriminant23ClassKernel 1 x) (discriminant23ClassKernel discriminant23NormTwoClass x)).symm)
      measurableSet_Ioi
  · rw [discriminant23CharacterFold, discriminant23_classLambdaZero_eq_fold,
      discriminant23_classLambdaZero_eq_fold, ← integral_sub hp hq]
    simp only [classKernelDifference, mul_sub]

/-- The two Mellin weights acquire reciprocal factors under a spectral step. -/
theorem weight_step (w h : ℂ) {x : ℝ} (hx : 0 < x) :
    discriminant23FoldWeight (w+h) x - discriminant23FoldWeight w x =
      (x : ℂ)^(w-1) * ((x : ℂ)^h - 1) + (x : ℂ)^(-w) * ((x : ℂ)^(-h) - 1) := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  unfold discriminant23FoldWeight
  rw [show w+h-1 = (w-1)+h by ring, show -(w+h) = -w + -h by ring,
    Complex.cpow_add (w-1) h hn, Complex.cpow_add (-w) (-h) hn]
  ring

/-- Signed change computed from the two class kernels at a specified spectral step. -/
def stepIntegral (w h : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 1,
    ((x : ℂ)^(w-1) * ((x : ℂ)^h - 1) + (x : ℂ)^(-w) * ((x : ℂ)^(-h) - 1)) *
      classKernelDifference x

theorem characterFold_step (w h : ℂ) :
    discriminant23CharacterFold (w+h) - discriminant23CharacterFold w = stepIntegral w h := by
  obtain ⟨hs, es⟩ := fold_integral (w+h)
  obtain ⟨hw, ew⟩ := fold_integral w
  rw [es, ew, ← integral_sub hs hw]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change discriminant23FoldWeight (w+h) x * classKernelDifference x -
    discriminant23FoldWeight w x * classKernelDifference x = _
  rw [← sub_mul, weight_step w h (zero_lt_one.trans hx)]

/-- Every point may use its own step. The signed changes give one endpoint difference. -/
theorem sum_steps (v : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range n, stepIntegral (v j) (v (j+1)-v j) =
      discriminant23CharacterFold (v n) - discriminant23CharacterFold (v 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← characterFold_step,
      show v n + (v (n+1) - v n) = v (n+1) by ring]
    ring

/-- A certified anchor and signed step estimates exclude an endpoint zero whenever
the total error is smaller than the magnitude of the reconstructed value. -/
theorem nonzero_of_step_enclosures (v : ℕ → ℂ) (n : ℕ) (a : ℂ) (e₀ : ℝ)
    (d : ℕ → ℂ) (e : ℕ → ℝ) (hbase : ‖discriminant23CharacterFold (v 0) - a‖ ≤ e₀)
    (hinc : ∀ j ∈ Finset.range n, ‖stepIntegral (v j) (v (j+1)-v j) - d j‖ ≤ e j)
    (hmargin : e₀ + ∑ j ∈ Finset.range n, e j < ‖a + ∑ j ∈ Finset.range n, d j‖) :
    discriminant23CharacterFold (v n) ≠ 0 := by
  have herr : ‖∑ j ∈ Finset.range n, (stepIntegral (v j) (v (j+1)-v j) - d j)‖ ≤
      ∑ j ∈ Finset.range n, e j := (norm_sum_le _ _).trans (Finset.sum_le_sum hinc)
  rw [Finset.sum_sub_distrib, sum_steps] at herr
  intro hz
  have total := (norm_add_le (discriminant23CharacterFold (v 0) - a)
    ((discriminant23CharacterFold (v n) - discriminant23CharacterFold (v 0)) -
      ∑ j ∈ Finset.range n, d j)).trans (add_le_add hbase herr)
  have hsum : discriminant23CharacterFold (v 0) - a +
      ((discriminant23CharacterFold (v n) - discriminant23CharacterFold (v 0)) -
        ∑ j ∈ Finset.range n, d j) = -(a + ∑ j ∈ Finset.range n, d j) := by rw [hz]; ring
  rw [hsum, norm_neg] at total
  exact (not_lt_of_ge total) hmargin

end
end SexticPointDifferences

#print axioms SexticPointDifferences.weight_step
#print axioms SexticPointDifferences.characterFold_step
#print axioms SexticPointDifferences.sum_steps
#print axioms SexticPointDifferences.nonzero_of_step_enclosures
