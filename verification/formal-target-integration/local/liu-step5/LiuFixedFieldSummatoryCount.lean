import LiuFixedFieldFourCut
import LiuRieszSummatoryTailPort

namespace FieldTarget.LiuStepFive

open Filter Finset MeasureTheory Set
open scoped Topology Classical

noncomputable section

/-- The summatory error weighted by the derivative of the reciprocal. -/
def weightedSummatoryError (a : ℕ → ℝ) (κ : ℝ) (t : ℝ) : ℝ :=
  ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) - κ * t) / t ^ 2

private theorem eventually_tail_of_integrable_summatory_error (a : ℕ → ℝ) (κ : ℝ)
    (hInt : IntegrableOn (weightedSummatoryError a κ) (Ioi 1)) :
    ∃ H : ℝ, ∀ᶠ x : ℝ in atTop,
      ((TauCeti.rieszSum (fun n ↦ (a n : ℂ)) x).re -
        (κ * x * (Real.log x - 1) + H * x)) / x =
        -(∫ t in Ioi x, weightedSummatoryError a κ t) := by
  let C := ∫ t in Ioi (1 : ℝ), weightedSummatoryError a κ t
  refine ⟨κ + C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 := zero_lt_one.trans_le hx
  have heq :
      (fun t : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (a n : ℂ)) - (κ : ℂ) * (t : ℂ)) /
        (t : ℂ) ^ 2) = fun t ↦ (weightedSummatoryError a κ t : ℂ) := by
    funext t
    push_cast [weightedSummatoryError]
    rfl
  have hIntComplex :
      IntegrableOn (fun t : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (a n : ℂ)) -
        (κ : ℂ) * (t : ℂ)) / (t : ℂ) ^ 2) (Ioi 1) :=
    heq.symm ▸ hInt.ofReal
  have hTail := SummatoryTail.rieszSum_div_sub_log_sub_integral_eq_neg_integral
    (fun n ↦ (a n : ℂ)) (κ : ℂ) hIntComplex hx
  rw [heq, integral_complex_ofReal, integral_complex_ofReal] at hTail
  have hr := congrArg Complex.re hTail
  simp only [Complex.sub_re, Complex.div_ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.neg_re] at hr
  calc
    _ = (TauCeti.rieszSum (fun n ↦ (a n : ℂ)) x).re / x - κ * Real.log x - C := by
      field_simp [hx0.ne']
      ring
    _ = _ := hr

/-- A fixed modulus's integrable weighted summatory error supplies the actual split-prime count. -/
theorem eventually_split_count_fixed_modulus_of_integrable_summatory_error
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (q : ℕ) [NeZero q] {κ : ℝ}
    (hκ : 0 < κ)
    (hInt : IntegrableOn (weightedSummatoryError (splitResidueClass K q) κ) (Ioi 1)) :
    ∀ᶠ Y : ℝ in atTop, κ / 32 * (Y / Real.log Y) ≤ ((dyadicSplitPrimes K q Y).card : ℝ) := by
  obtain ⟨H, hTail⟩ := eventually_tail_of_integrable_summatory_error (splitResidueClass K q) κ hInt
  let E := κ / 192
  have hE : 0 < E := div_pos hκ (by norm_num)
  have he : 24 * E ≤ κ / 8 := by dsimp [E]; linarith
  have hRead := eventually_four_readings_of_tail_integral (F := splitReading K q) hE hTail
  filter_upwards [eventually_split_count_of_four_readings K hκ, hRead] with Y hCount hRead
  exact hCount q H E he hRead

/-- In modulus one it suffices to use the native unscaled number-field Mangoldt error. -/
theorem eventually_split_count_one_of_integrable_fixedField_error
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hInt : IntegrableOn (weightedSummatoryError (numberFieldMangoldt K) 1) (Ioi 1)) :
    ∀ᶠ Y : ℝ in atTop, (Module.finrank ℚ K : ℝ)⁻¹ / 32 * (Y / Real.log Y) ≤
      ((dyadicSplitPrimes K 1 Y).card : ℝ) := by
  obtain ⟨H, hTail⟩ := eventually_tail_of_integrable_summatory_error (numberFieldMangoldt K) 1 hInt
  exact eventually_split_count_one_of_tail_integral K
    (g := weightedSummatoryError (numberFieldMangoldt K) 1) (H := H)
    (by simpa only [one_mul, fixedFieldRieszReading] using hTail)

#print axioms FieldTarget.LiuStepFive.eventually_split_count_fixed_modulus_of_integrable_summatory_error
#print axioms FieldTarget.LiuStepFive.eventually_split_count_one_of_integrable_fixedField_error

end
end FieldTarget.LiuStepFive
