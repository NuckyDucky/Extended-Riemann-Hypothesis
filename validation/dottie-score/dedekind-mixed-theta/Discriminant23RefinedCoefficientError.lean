import Discriminant23RefinedCoefficientData

namespace FieldTarget

open Complex Finset

noncomputable section

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

private def refinedPanelWeight (i : Fin 24) : ℝ :=
  (gauss24RefinedWeight i : ℝ) * (5 / 512)

private def refinedPanelMoment (p : ℕ) (i : Fin 24) (k : ℕ) : ℝ :=
  refinedPanelNode p i ^ k / k.factorial

private theorem refinedWeight_eq (i : Fin 24) :
    (refinedPanelWeight i : ℂ) = (5 * ((gauss24RefinedPair i).2 : ℂ)) / refinedWeightDenominator := by
  unfold refinedPanelWeight gauss24RefinedWeight rationalPanelIntegerWeight
    refinedWeightDenominator gauss24RefinedDenominator
  push_cast
  ring

private theorem refinedMoment_eq (p : ℕ) (i : Fin 24) (k : ℕ) :
    (refinedPanelMoment p i k : ℂ) =
      (refinedPanelNodeNumerator p i : ℂ) ^ k / refinedMomentDenominator k := by
  rw [refinedPanelMoment, refinedPanelNode_rational, refinedMomentDenominator]
  push_cast
  rw [div_pow, div_div]

private theorem refinedMoment_mem {p : ℕ} (hp : p < 128) (i : Fin 24) (k : ℕ) :
    0 ≤ refinedPanelMoment p i k ∧ refinedPanelMoment p i k ≤ 160 := by
  have hu := (refinedPanelNode_mem hp i).1
  have hNonneg (j : ℕ) : 0 ≤ refinedPanelMoment p i j :=
    div_nonneg (pow_nonneg hu j) (by positivity)
  refine ⟨hNonneg k, ?_⟩
  have hOne : refinedPanelMoment p i k ≤ ∑ j ∈ range (k + 1), refinedPanelMoment p i j :=
    Finset.single_le_sum (fun j _ ↦ hNonneg j) (mem_range.mpr (Nat.lt_succ_self k))
  exact hOne.trans ((Real.sum_le_exp_of_nonneg hu (k + 1)).trans (refinedPanelExp_le hp i))

private theorem refined_heat_eq (p : ℕ) (i : Fin 24) :
    Complex.exp (-(discriminant23ThetaScale : ℂ) * Complex.exp (refinedPanelNode p i : ℂ)) =
      (refinedPanelHeat p i : ℂ) := by
  unfold refinedPanelHeat
  push_cast
  rfl

private theorem refined_polynomial_eq (b : ℤ) (p : ℕ) (i : Fin 24) :
    discriminant23ClassCombinationPolynomial (b : ℝ) 128 (refinedPanelHeat p i : ℂ) =
      refinedPanelTheta true p i + (b : ℂ) * refinedPanelTheta false p i := by
  simp only [discriminant23ClassCombinationPolynomial, refinedPanelTheta, gaussThetaForm,
    ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_intCast]

private theorem norm_fold_sum_error {a a' b b' scale : ℂ} {e₁ e₂ : ℝ}
    (ha : ‖a - a'‖ ≤ e₁) (hb : ‖b - b'‖ ≤ e₂) :
    ‖(a + scale * b) - (a' + scale * b')‖ ≤ e₁ + ‖scale‖ * e₂ := by
  rw [show (a + scale * b) - (a' + scale * b') = (a - a') + scale * (b - b') by ring]
  exact (norm_add_le _ _).trans
    (add_le_add ha (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)))

private theorem norm_polynomial_phase_error {t x x' y y' z z' : ℂ}
    (ht : ‖t‖ ≤ 160) (hx : ‖x‖ ≤ 160) (hy : ‖y‖ ≤ 1587) (hz : ‖z‖ ≤ 2)
    (hxE : ‖x - x'‖ ≤ 1 / 10 ^ 65) (hyE : ‖y - y'‖ ≤ 3 / 10 ^ 59)
    (hzE : ‖z - z'‖ ≤ 2 / 10 ^ 70) :
    ‖t * x * y * z - t * x' * y' * z'‖ ≤ 2 / 10 ^ 54 := by
  have hx' : ‖x'‖ ≤ 161 := by
    have h := norm_le_norm_sub_add x' x
    rw [norm_sub_rev] at h
    linarith only [h, hx, hxE]
  have hy' : ‖y'‖ ≤ 1590 := by
    have h := norm_le_norm_sub_add y' y
    rw [norm_sub_rev] at h
    linarith only [h, hy, hyE]
  have hFirst : ‖(x - x') * y * z‖ ≤ (1 / 10 ^ 65 : ℝ) * 1587 * 2 := by
    simp only [norm_mul]
    gcongr
  have hSecond : ‖x' * (y - y') * z‖ ≤ 161 * (3 / 10 ^ 59 : ℝ) * 2 := by
    simp only [norm_mul]
    gcongr
  have hThird : ‖x' * y' * (z - z')‖ ≤ 161 * 1590 * (2 / 10 ^ 70 : ℝ) := by
    simp only [norm_mul]
    gcongr
  rw [show t * x * y * z - t * x' * y' * z' =
    t * ((x - x') * y * z + x' * (y - y') * z + x' * y' * (z - z')) by ring, norm_mul]
  have h := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hFirst hSecond)) hThird)
  exact (mul_le_mul ht h (norm_nonneg _) (by norm_num)).trans (by norm_num)

private theorem refinedPanelCoefficient_scaled (b : ℤ) (p : ℕ) (i : Fin 24) (k : ℕ)
    (t : GaussPanelTrace) :
    gaussianScaled (refinedPanelCoefficientNumerator b p i k t)
        (refinedCoefficientDenominator k) =
      (refinedPanelWeight i : ℂ) * (refinedPanelMoment p i k : ℂ) *
        (refinedExpValue t.expNode : ℂ) *
        ((refinedExpValue t.principal : ℂ) + (b : ℂ) * (refinedExpValue t.other : ℂ)) *
        gaussianScaled (t.phases.plus + (((-1 : ℤ) ^ k : ℤ) : GaussianInt) * t.phases.minus)
          refinedExpScale := by
  rw [refinedPanelCoefficientNumerator_eq_mul, refinedWeight_eq, refinedMoment_eq]
  simp only [gaussianScaled, refinedCoefficientDenominator, refinedExpValue,
    GaussianInt.toComplex_mul, GaussianInt.toComplex_add, map_intCast, map_ofNat, map_pow,
    Int.cast_mul, Int.cast_pow, Int.cast_add,
    Int.cast_ofNat, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast,
    Nat.cast_mul, Nat.cast_pow]
  have hW : (refinedWeightDenominator : ℂ) ≠ 0 := by norm_num [refinedWeightDenominator]
  have hM : (refinedMomentDenominator k : ℂ) ≠ 0 := by
    have hNode : 0 < refinedPanelNodeDenominator := by norm_num [refinedPanelNodeDenominator]
    have hPos : 0 < refinedMomentDenominator k :=
      Nat.mul_pos (Nat.pow_pos hNode) (Nat.factorial_pos k)
    exact_mod_cast hPos.ne'
  have hS : (refinedExpScale : ℂ) ≠ 0 := by norm_num [refinedExpScale]
  field_simp

private theorem refinedExp_norm_le_one {z : ℂ} {u : ℝ} (hz : z.re ≤ 0) (hu : 0 ≤ u) :
    ‖Complex.exp (z * (u : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, mul_comm, Complex.re_ofReal_mul]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu hz)

private theorem refinedPhaseSum_error {p : ℕ} (hp : p < 128) (i : Fin 24) (k : ℕ) :
    let c := discriminant23Height58TaylorCenter
    let u := refinedPanelNode p i
    let t := refinedPanelTrace p i
    ‖(Complex.exp ((c - 1) * (u : ℂ)) + (-1 : ℂ) ^ k * Complex.exp (-c * (u : ℂ))) -
      gaussianScaled (t.phases.plus + (((-1 : ℤ) ^ k : ℤ) : GaussianInt) * t.phases.minus)
        refinedExpScale‖ ≤ 2 / 10 ^ 70 := by
  have hPlus := refinedPhase_error (a := -1) (b := 232)
    (by norm_num) (by norm_num) (by norm_num) hp i
  have hMinus := refinedPhase_error (a := -3) (b := -232)
    (by norm_num) (by norm_num) (by norm_num) hp i
  rw [show gaussExpMultiplier (-1) 232 = discriminant23Height58TaylorCenter - 1 by
    apply Complex.ext <;> norm_num [gaussExpMultiplier, discriminant23Height58TaylorCenter,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]] at hPlus
  rw [show gaussExpMultiplier (-3) (-232) = -discriminant23Height58TaylorCenter by
    apply Complex.ext <;> norm_num [gaussExpMultiplier, discriminant23Height58TaylorCenter,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]] at hMinus
  have h := norm_fold_sum_error (scale := (-1 : ℂ) ^ k) hPlus hMinus
  simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
  have hBudget : (1 / 10 ^ 70 : ℝ) + 1 / 10 ^ 70 ≤ 2 / 10 ^ 70 := by norm_num
  have hSign : ((((-1 : ℤ) ^ k : ℤ) : GaussianInt) : ℂ) = (-1 : ℂ) ^ k := by
    rw [map_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
  simpa only [refinedPanelTrace, refinedPhaseValues, gaussianScaled, GaussianInt.toComplex_add,
    GaussianInt.toComplex_mul, hSign, add_div, mul_div_assoc] using h.trans hBudget

private theorem refinedPanelCoefficient_error (b : ℤ) (hb : |(b : ℝ)| ≤ 2) {p k : ℕ}
    (hp : p < 128) (i : Fin 24) :
    let u := refinedPanelNode p i
    let c := discriminant23Height58TaylorCenter
    ‖(refinedPanelWeight i : ℂ) * discriminant23ClassCombinationMellinDensity (b : ℝ) 128 u *
        ((u : ℂ) ^ k / (k.factorial : ℂ)) *
        (Complex.exp ((c - 1) * (u : ℂ)) + (-1 : ℂ) ^ k * Complex.exp (-c * (u : ℂ))) -
      gaussianScaled (refinedPanelCoefficientNumerator b p i k (refinedPanelTrace p i))
        (refinedCoefficientDenominator k)‖ ≤ refinedPanelWeight i * (2 / 10 ^ 54) := by
  let u := refinedPanelNode p i
  let c := discriminant23Height58TaylorCenter
  let w := refinedPanelWeight i
  let m : ℂ := (refinedPanelMoment p i k : ℝ)
  let t := refinedPanelTrace p i
  let x := Complex.exp (u : ℂ)
  let x' : ℂ := (refinedExpValue t.expNode : ℝ)
  let y := discriminant23ClassCombinationPolynomial (b : ℝ) 128 (refinedPanelHeat p i : ℂ)
  let y' : ℂ := (refinedExpValue t.principal : ℝ) + (b : ℂ) * (refinedExpValue t.other : ℝ)
  let z := Complex.exp ((c - 1) * (u : ℂ)) + (-1 : ℂ) ^ k * Complex.exp (-c * (u : ℂ))
  let z' := gaussianScaled (t.phases.plus + (((-1 : ℤ) ^ k : ℤ) : GaussianInt) * t.phases.minus)
    refinedExpScale
  have hw : 0 ≤ w := mul_nonneg (gauss24Refined_weight_nonneg _) (by norm_num)
  have hu := (refinedPanelNode_mem hp i).1
  have hm : ‖m‖ ≤ 160 := by
    rw [show m = (refinedPanelMoment p i k : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (refinedMoment_mem hp i k).1]
    exact (refinedMoment_mem hp i k).2
  have hx₀ : 1 ≤ ‖x‖ := by
    rw [show x = Complex.exp (u : ℂ) from rfl, Complex.norm_exp, Complex.ofReal_re]
    exact Real.one_le_exp_iff.mpr hu
  have hx : ‖x‖ ≤ 160 := by
    rw [show x = Complex.exp (u : ℂ) from rfl, Complex.norm_exp, Complex.ofReal_re]
    exact refinedPanelExp_le hp i
  have hy : ‖y‖ ≤ 1587 := by
    have hSide : Nat.sqrt (10 * 128 / 9) = 11 := by decide +kernel
    have h := discriminant23_classCombination_density_norm_le_box hb
      (z := (u : ℂ)) (by simp) 128
    rw [refined_heat_eq] at h
    calc
      _ ≤ ‖x‖ * ‖y‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hx₀ (norm_nonneg y)
      _ = ‖x * y‖ := (norm_mul _ _).symm
      _ ≤ _ := h.trans (by rw [discriminant23DensityCeiling, hSide]; norm_num)
  have hz : ‖z‖ ≤ 2 := by
    have hA : ‖Complex.exp ((c - 1) * (u : ℂ))‖ ≤ 1 :=
      refinedExp_norm_le_one (by norm_num [c, discriminant23Height58TaylorCenter]) hu
    have hB : ‖Complex.exp (-c * (u : ℂ))‖ ≤ 1 :=
      refinedExp_norm_le_one (by norm_num [c, discriminant23Height58TaylorCenter]) hu
    dsimp only [z]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    linarith only [hA, hB]
  have hxE : ‖x - x'‖ ≤ (1 / 10 ^ 65 : ℝ) := by
    dsimp only [x, x', t, refinedPanelTrace]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact refinedPanelPositiveExp_error hp i
  have hyE : ‖y - y'‖ ≤ (3 / 10 ^ 59 : ℝ) := by
    dsimp only [y, y', t, refinedPanelTrace]
    rw [refined_polynomial_eq]
    have h := norm_fold_sum_error (scale := (b : ℂ))
      (refinedPanelTheta_error true hp i) (refinedPanelTheta_error false hp i)
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_right hb (by positivity :
      (0 : ℝ) ≤ 1 / 10 ^ 59)])
  have hzE : ‖z - z'‖ ≤ (2 / 10 ^ 70 : ℝ) := refinedPhaseSum_error hp i k
  dsimp only
  rw [refinedPanelCoefficient_scaled, discriminant23ClassCombinationMellinDensity, refined_heat_eq]
  have hMoment : ((u : ℂ) ^ k / (k.factorial : ℂ)) = m := by
    simp only [m, u, refinedPanelMoment, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hMoment]
  change ‖(w : ℂ) * (x * y) * m * z - (w : ℂ) * m * x' * y' * z'‖ ≤ _
  rw [show (w : ℂ) * (x * y) * m * z - (w : ℂ) * m * x' * y' * z' =
    (w : ℂ) * (m * x * y * z - m * x' * y' * z') by ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (norm_polynomial_phase_error hm hx hy hz hxE hyE hzE) hw

/-- Compare the exact finite Taylor coefficient with an integer numerator.
Each degree uses its common denominator, with no rounding of the moments. -/
theorem discriminant23_refinedCoefficient_approximation {b : ℤ} (hb : |(b : ℝ)| ≤ 2) (k : ℕ) :
    ‖discriminant23ClassCombinationRefinedTaylorCoeff (b : ℝ) 128 5 128
        discriminant23Height58TaylorCenter k -
      gaussianScaled (refinedCoefficientNumerator b k) (refinedCoefficientDenominator k)‖ ≤
      1 / 10 ^ 52 := by
  let nodes := rationalFoldedNodeIndices 24 128
  let approximate (p : ℕ × Fin 24) := refinedPanelCoefficientNumerator b p.1 p.2 k
    (refinedPanelTrace p.1 p.2)
  have hGrid : gaussianScaled (refinedCoefficientNumerator b k) (refinedCoefficientDenominator k) =
      ∑ p ∈ nodes, gaussianScaled (approximate p) (refinedCoefficientDenominator k) := by
    simp only [gaussianScaled, refinedCoefficientNumerator, map_sum, sum_div, nodes,
      rationalFoldedNodeIndices, Finset.sum_product, approximate]
    exact Fin.sum_univ_eq_sum_range (fun p ↦ ∑ i : Fin 24,
      (refinedPanelCoefficientNumerator b p i k (refinedPanelTrace p i) : ℂ) /
        (refinedCoefficientDenominator k : ℂ)) 128
  rw [discriminant23ClassCombinationRefinedTaylorCoeff, rationalFoldedMellinTaylorCoeff_eq_sum,
    hGrid, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans
    (b := ∑ p ∈ nodes, refinedPanelWeight p.2 * (2 / 10 ^ 54)) (Finset.sum_le_sum ?_) ?_)
  · intro p hp
    have hp' : p.1 < 128 := by
      change p ∈ range 128 ×ˢ (univ : Finset (Fin 24)) at hp
      exact mem_range.mp (mem_product.mp hp).1
    have h := refinedPanelCoefficient_error (k := k) b hb hp' p.2
    norm_num [nodes, approximate, refinedPanelNode, refinedPanelWeight] at h ⊢
    exact h
  · rw [← Finset.sum_mul]
    have hW := gauss24Refined_weight_abs_sum_le
    simp_rw [abs_of_nonneg (gauss24Refined_weight_nonneg _)] at hW
    have hTotal : (∑ p ∈ nodes, refinedPanelWeight p.2) ≤ 15 / 4 := by
      rw [show (∑ p ∈ nodes, refinedPanelWeight p.2) =
        (128 : ℝ) * ((∑ i : Fin 24, (gauss24RefinedWeight i : ℝ)) * (5 / 512)) by
        dsimp only [nodes]
        rw [rationalFoldedNodeIndices, Finset.sum_product]
        simp [refinedPanelWeight, ← Finset.sum_mul]]
      linarith only [hW]
    exact (mul_le_mul_of_nonneg_right hTotal (by positivity)).trans (by norm_num)

#print axioms discriminant23_refinedCoefficient_approximation

end
end FieldTarget
