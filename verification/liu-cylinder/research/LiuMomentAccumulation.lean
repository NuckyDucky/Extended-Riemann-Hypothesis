import LiuMomentWeights

/-! Convert certified per-term enclosures on a 2^96 grid to the final
2^64 input table. The exact integer sum is rounded once, with no assumption of
cancellation. This applies to individual terms or to certified block sums. -/

open Finset
namespace QuarticModel.LiuMoments

open DottieFixedIntervals
open private signedTerm from DottieSignedMoments

/-- 32 guard bits beyond the 64 fractional bits of the input table. -/
def guardScale : ℤ := 4294967296

def accumulate (n : ℕ) (f : ℕ → ℤ × ℤ) : ℤ × ℤ :=
  (((∑ i ∈ range n, (f i).1) + 2147483648) / guardScale,
   ((∑ i ∈ range n, (f i).2) + 2147483648) / guardScale)

noncomputable section

def fineDecode (p : ℤ × ℤ) : ℂ :=
  ⟨(p.1:ℝ) / ((scale:ℝ)*guardScale), (p.2:ℝ) / ((scale:ℝ)*guardScale)⟩

private theorem guard_round {a : ℤ} {x : ℝ}
    (h : x * (scale:ℝ) * guardScale = (a:ℝ)) :
    (a+2147483648) / guardScale = ⌊x * (scale:ℝ) + 1/2⌋ := by
  rw [← Int.mul_cast_floor_div_cancel_of_pos (by decide : 0 < guardScale), add_mul, h]
  norm_num [guardScale, ← Int.cast_add]

theorem accumulate_eq (n : ℕ) (f : ℕ → ℤ × ℤ) :
    accumulate n f = nearest (∑ i ∈ range n, fineDecode (f i)) := by
  apply Prod.ext
  · apply guard_round
    rw [Complex.re_sum, sum_mul, sum_mul, Int.cast_sum]
    apply sum_congr rfl
    intro i _
    simp only [fineDecode]
    field_simp [real_scale_pos.ne', show (guardScale:ℝ) ≠ 0 by norm_num [guardScale]]
  · apply guard_round
    rw [Complex.im_sum, sum_mul, sum_mul, Int.cast_sum]
    apply sum_congr rfl
    intro i _
    simp only [fineDecode]
    field_simp [real_scale_pos.ne', show (guardScale:ℝ) ≠ 0 by norm_num [guardScale]]

/-- Sufficient per-term or per-block accuracy for the final dot product. -/
theorem accumulate_error {n : ℕ} (hn : n ≤ 2^31) (x : ℕ → ℂ) (f : ℕ → ℤ × ℤ)
    (hf : ∀ i < n, ‖x i - fineDecode (f i)‖ ≤ 2 / (2^96:ℝ)) :
    ‖(∑ i ∈ range n, x i) - decode (accumulate n f)‖ ≤ 2 / (scale:ℝ) := by
  have hh : ‖(∑ i ∈ range n, x i) - ∑ i ∈ range n, fineDecode (f i)‖ ≤ 1 / (scale:ℝ) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range n, (2 / (2^96:ℝ)) :=
        sum_le_sum (fun i hi ↦ hf i (mem_range.mp hi))
      _ = n * (2 / (2^96:ℝ)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (2:ℝ)^31 * (2 / (2^96:ℝ)) := by gcongr; exact_mod_cast hn
      _ = _ := by norm_num [scale]
  rw [accumulate_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ range n, fineDecode (f i)) _).trans ?_
  exact (add_le_add hh (nearest_error _)).trans_eq (by ring)

/-- The index i is zero-based. The corresponding Dirichlet term uses i+1. -/
def inputTerm (j i : ℕ) : ℂ :=
  signedTerm archivedLatticeCoeff dottieSharpCenter i *
    ((-(Real.log (i+1)) : ℝ) : ℂ)^j / (j.factorial:ℂ) / 32^j

theorem inputTerm_sum (j : ℕ) :
    ∑ i ∈ range dottiePrefixEnd, inputTerm j i = inputMoment j := by
  rw [inputMoment, normalized, signedMoment, Finset.sum_div]
  rfl

theorem accumulated_input (j : ℕ) (f : ℕ → ℤ × ℤ)
    (hf : ∀ i < dottiePrefixEnd, ‖inputTerm j i - fineDecode (f i)‖ ≤ 2 / (2^96:ℝ)) :
    ‖inputMoment j - decode (accumulate dottiePrefixEnd f)‖ ≤ 2 / (scale:ℝ) := by
  rw [← inputTerm_sum]
  exact accumulate_error (by norm_num [dottiePrefixEnd]) (inputTerm j) f hf

theorem accumulated_twelve {d : ℂ} (hd : ‖d‖ ≤ 67/2048) (f : ℕ → ℕ → ℤ × ℤ)
    (hf : ∀ j < 12, ∀ i < dottiePrefixEnd,
      ‖inputTerm j i - fineDecode (f j i)‖ ≤ 2 / (2^96:ℝ)) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      decode (integerDot (fun j ↦ accumulate dottiePrefixEnd (f j)) (twelveWeightTicks d))‖ <
        850 / 10^15 :=
  finite_twelve hd _ (fun j hj ↦ accumulated_input j _ (hf j hj))

theorem accumulated_eleven {d : ℂ} (hd : ‖d‖ ≤ 1/32) (f : ℕ → ℕ → ℤ × ℤ)
    (hf : ∀ j < 11, ∀ i < dottiePrefixEnd,
      ‖inputTerm j i - fineDecode (f j i)‖ ≤ 2 / (2^96:ℝ)) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      decode (elevenDot (fun j ↦ accumulate dottiePrefixEnd (f j)) (elevenWeightTicks d))‖ <
        935 / 10^14 :=
  finite_eleven hd _ (fun j hj ↦ accumulated_input j _ (hf j hj))

/-- Coordinate intervals of radius one fine tick imply the required norm bound. -/
theorem fine_enclosure {z : ℂ} {p : ℤ × ℤ}
    (hr : |z.re * (2:ℝ)^96 - p.1| ≤ 1) (hi : |z.im * (2:ℝ)^96 - p.2| ≤ 1) :
    ‖z - fineDecode p‖ ≤ 2 / (2^96:ℝ) := by
  have h : (scale:ℝ) * guardScale = 2^96 := by norm_num [scale, guardScale]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, fineDecode, h]
  rw [← mul_div_cancel_right₀ z.re (by positivity : (2:ℝ)^96 ≠ 0),
    ← mul_div_cancel_right₀ z.im (by positivity : (2:ℝ)^96 ≠ 0),
    ← sub_div, ← sub_div, abs_div, abs_div, ← add_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^96)]
  exact div_le_div_of_nonneg_right ((add_le_add hr hi).trans (by norm_num)) (by positivity)

end
end QuarticModel.LiuMoments
