import Discriminant23Height100Theta

namespace FieldTarget

open Complex Finset Set

noncomputable section

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

def height100DensityOfValues (b expNode principal other : ℤ) : GaussianInt :=
  ⟨expNode * (principal + b * other), 0⟩

def height100FoldedSample (b : ℤ) (p : ℕ × Fin 96) : FoldedIntegerSample :=
  ⟨height100DensityOfValues b (height100PositiveExpNumerator p.1 p.2)
      (height100ThetaNumerator true p.1 p.2) (height100ThetaNumerator false p.1 p.2),
    height100Phase (-1) 400 p.1 p.2, height100Phase (-3) (-400) p.1 p.2⟩

def height100IntegerCoefficientNumerator (b : ℤ) (k : ℕ) : GaussianInt :=
  rationalFoldedIntegerCoefficientNumerator chebyshev96NodeDenominator 5 64
    chebyshev96Row (height100FoldedSample b) k

def height100IntegerCoefficientDenominator (k : ℕ) : ℕ :=
  rationalFoldedSplitCoefficientDenominator chebyshev96NodeDenominator chebyshev96WeightDenominator
    5 64 (height100ExpScale ^ 2) height100ExpScale k

theorem height100IntegerCoefficientDenominator_pos (k : ℕ) :
    0 < height100IntegerCoefficientDenominator k :=
  rationalFoldedSplitCoefficientDenominator_pos (by decide) (by decide +kernel) (by decide)
    (by norm_num [height100ExpScale]) (by norm_num [height100ExpScale]) 5 k

private theorem scaled_density (b expNode principal other : ℤ) :
    gaussianScaled (height100DensityOfValues b expNode principal other) (height100ExpScale ^ 2) =
      (height100ExpValue expNode : ℂ) *
        ((height100ExpValue principal : ℂ) + (b : ℂ) * (height100ExpValue other : ℂ)) := by
  have hS : (height100ExpScale : ℂ) ≠ 0 := by norm_num [height100ExpScale]
  simp only [gaussianScaled, height100DensityOfValues, GaussianInt.toComplex_def', Int.cast_zero,
    zero_mul, add_zero, height100ExpValue, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_natCast, Nat.cast_pow]
  push_cast
  field_simp

private theorem density_at_node (b : ℤ) (p : ℕ) (i : Fin 96) :
    discriminant23ExactPanelDensity (b : ℝ) 200 (height100Node p i : ℂ) =
      (Real.exp (height100Node p i) : ℂ) *
        (height100Theta true p i + (b : ℂ) * height100Theta false p i) := by
  unfold discriminant23ExactPanelDensity discriminant23ClassCombinationPolynomial height100Theta
    gaussThetaForm height100Heat
  simp only [ite_true, Bool.false_eq_true, ite_false, ← Complex.ofReal_exp, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_intCast]

theorem height100_density_sample_error (b : ℤ) (hb : |(b : ℝ)| ≤ 2)
    {p : ℕ} (hp : p < 64) (i : Fin 96) :
    ‖discriminant23ExactPanelDensity (b : ℝ) 200 (height100Node p i : ℂ) -
      gaussianScaled (height100FoldedSample b (p, i)).density (height100ExpScale ^ 2)‖ ≤
      1 / 10 ^ 76 := by
  let E : ℂ := (Real.exp (height100Node p i) : ℂ)
  let E' : ℂ := (height100ExpValue (height100PositiveExpNumerator p i) : ℂ)
  let U := height100Theta true p i + (b : ℂ) * height100Theta false p i
  let U' : ℂ := (height100ExpValue (height100ThetaNumerator true p i) : ℂ) +
    (b : ℂ) * (height100ExpValue (height100ThetaNumerator false p i) : ℂ)
  have hE : ‖E - E'‖ ≤ 1 / 10 ^ 84 := by
    simpa only [E, E', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
      height100_positive_exp_error hp i
  have hE' : ‖E'‖ ≤ 161 := by
    have h := norm_le_norm_sub_add E' E
    rw [norm_sub_rev] at h
    have hEn : ‖E‖ ≤ 160 := by
      dsimp only [E]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      exact height100_exp_le hp i
    linarith only [h, hEn, hE]
  have hB : ‖(b : ℂ)‖ ≤ 2 := by rwa [Complex.norm_intCast]
  have hU : ‖U‖ ≤ 900 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h := add_le_add (height100Theta_norm_le true p i)
      (mul_le_mul hB (height100Theta_norm_le false p i) (norm_nonneg _) (by norm_num))
    exact h.trans_eq (by norm_num)
  have hU' : ‖U - U'‖ ≤ 3 / 10 ^ 79 := by
    have hEq : U - U' =
        (height100Theta true p i - (height100ExpValue (height100ThetaNumerator true p i) : ℂ)) +
          (b : ℂ) * (height100Theta false p i -
            (height100ExpValue (height100ThetaNumerator false p i) : ℂ)) := by
      unfold U U'
      ring
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h := add_le_add (height100_theta_error true hp i)
      (mul_le_mul hB (height100_theta_error false hp i) (norm_nonneg _) (by norm_num))
    exact h.trans_eq (by norm_num)
  rw [density_at_node]
  simp only [height100FoldedSample, scaled_density]
  change ‖E * U - E' * U'‖ ≤ _
  rw [show E * U - E' * U' = (E - E') * U + E' * (U - U') by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul hE hU (norm_nonneg _) (by norm_num))
    (mul_le_mul hE' hU' (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem height100_integer_coefficient_error (b : ℤ) (hb : |(b : ℝ)| ≤ 2) (k : ℕ) :
    ‖discriminant23ClassCombinationExactPanelTaylorCoeff (b : ℝ) 200 5 64
        discriminant23Height100Center k -
      gaussianScaled (height100IntegerCoefficientNumerator b k) (height100IntegerCoefficientDenominator k)‖ ≤
      1 / 10 ^ 73 := by
  let density (u : ℝ) := discriminant23ExactPanelDensity (b : ℝ) 200 (u : ℂ)
  have hD : 0 < chebyshev96NodeDenominator := by decide
  have hB : 0 < chebyshev96WeightDenominator := by decide +kernel
  have hP : 0 < (64 : ℕ) := by decide
  have hS : 0 < height100ExpScale := by norm_num [height100ExpScale]
  have hCeiling : discriminant23DensityCeiling 200 = 2523 := by
    have h : Nat.sqrt (10 * 200 / 9) = 14 := by decide +kernel
    norm_num [discriminant23DensityCeiling, h]
  have hDensity (u : ℝ) (_ : u ∈ Icc (0 : ℝ) (5 : ℚ)) : ‖density u‖ ≤ 2523 := by
    exact (discriminant23_classCombination_density_norm_le_box hb (z := (u : ℂ)) (by simp) 200).trans_eq
      hCeiling
  have h := rationalFoldedMellinTaylorCoeff_split_integer_error hD hB hP (pow_pos hS 2) hS
    (5 : ℚ) (by norm_num) chebyshev96Row height100_node_numerator_abs_le
    (W := 2) chebyshev96_weight_abs_sum.le density hDensity
    (c := discriminant23Height100Center)
    (by norm_num [discriminant23Height100Center]) (by norm_num [discriminant23Height100Center])
    (height100FoldedSample b) (ε := 1 / 10 ^ 76) (εPlus := 1 / 10 ^ 89) (εMinus := 1 / 10 ^ 89)
    (by positivity) (by positivity) (by positivity) (by
      intro p hp
      have hP' : p.1 < 64 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      exact ⟨height100_density_sample_error b hb hP' p.2, height100_plus_phase_error hP' p.2,
        height100_minus_phase_error hP' p.2⟩) k
  have hExp : Real.exp 5 ≤ 160 := (calc
    _ = Real.exp 1 ^ (5 : ℕ) := by
      rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    _ ≤ (11 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith only [Real.exp_one_lt_d9]) _).trans
      (by norm_num)
  refine h.trans ?_
  norm_num
  nlinarith only [hExp]

#print axioms height100IntegerCoefficientDenominator_pos
#print axioms height100_density_sample_error
#print axioms height100_integer_coefficient_error

end
end FieldTarget
