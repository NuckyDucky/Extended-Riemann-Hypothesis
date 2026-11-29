import RationalFoldedMellinQuadratureBound
import Gauss24RefinedFineMoments
import Discriminant23ClassMellinRefinedTaylor

namespace FieldTarget

open Complex Finset MeasureTheory
open scoped Interval

noncomputable section

set_option exponentiation.threshold 1024

private theorem density_ceiling_200 : discriminant23DensityCeiling 200 = 2523 := by
  have h : Nat.sqrt (10 * 200 / 9) = 14 := by decide +kernel
  norm_num [discriminant23DensityCeiling, h]

private theorem exp_nat_le (n : ℕ) : Real.exp (n : ℝ) ≤ (11 / 4 : ℝ) ^ n := by
  rw [show (n : ℝ) = n * (1 : ℝ) by rw [mul_one], Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith only [Real.exp_one_lt_d9]) _

private theorem radial_error_at_five_le :
    Real.exp (-(5 / 4 : ℝ) * Real.exp 5) ≤ (3 / 8 : ℝ) ^ (185 : ℕ) := by
  have hFive : (148 : ℝ) ≤ Real.exp 5 := by
    have h := Real.sum_le_exp_of_nonneg (x := (5 : ℝ)) (by norm_num) 16
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have hNeg : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, ← one_div, show (3 / 8 : ℝ) = 1 / (8 / 3) by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.exp_one_gt_d9])
  refine (Real.exp_le_exp.mpr (by linarith only [hFive] :
    -(5 / 4 : ℝ) * Real.exp 5 ≤ -185)).trans ?_
  rw [show (-185 : ℝ) = (185 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) hNeg _

private theorem quadrature_allowance_scaled {P : ℕ} {T R : ℝ}
    (hRatio₀ : 0 ≤ 5 / (2 * (P : ℝ) * R))
    (hRatio : 5 / (2 * (P : ℝ) * R) ≤ 5 / 768)
    (hOuterExp : (T + 1) * R = 51) (hInnerExp : (T + 1) * (5 / (P : ℝ)) ≤ 1) :
    rationalFoldedMellinQuadratureAllowance 5 R P 48 T 2523 3 (1 / (4 * 10 ^ 79)) ≤
      (5 / 4 : ℝ) * (5 * (2 * 2523 * (11 / 4 : ℝ) ^ 51 * (5 / 768 : ℝ) ^ 48 /
        (1 - 5 / 768)) + 4 * 2523 * (11 / 4) * (1 / (4 * 10 ^ 79))) := by
  have hOut : Real.exp (51 : ℝ) ≤ (11 / 4 : ℝ) ^ 51 := exp_nat_le 51
  have hIn : Real.exp ((T + 1) * (5 / (P : ℝ))) ≤ 11 / 4 :=
    (Real.exp_le_exp.mpr hInnerExp).trans
      (by linarith only [Real.exp_one_lt_d9])
  have hPow := pow_le_pow_left₀ hRatio₀ hRatio 48
  unfold rationalFoldedMellinQuadratureAllowance
  simp only [hOuterExp, show (2 : ℝ) + 3 = 5 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div₀ (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hOut (by positivity)) hPow
        (pow_nonneg hRatio₀ _) (by positivity)
    · norm_num
    · linarith only [hRatio]
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hIn (by positivity)

/-- A uniform bound on the degree-63 Taylor model of the class Mellin reading.
The number of quadrature panels grows linearly with the requested height. -/
theorem discriminant23_classCombination_taylor_error_with_scaled_panels
    {T : ℝ} (hHeight : 101 ≤ T) {P : ℕ} (hPanels : 768 * (T + 1) ≤ 102 * (P : ℝ))
    {b : ℝ} (hb : |b| ≤ 2) {c d : ℂ} (hc0 : 0 ≤ c.re) (hc1 : c.re ≤ 1)
    (hw0 : 0 ≤ (c + d).re) (hw1 : (c + d).re ≤ 1)
    (hT : |(c + d).im| ≤ T) (hd : ‖d‖ ≤ 63 / 256) :
    ‖discriminant23ClassCombinationReading b (c + d) -
      ∑ k ∈ Finset.range 64,
        discriminant23ClassCombinationRefinedTaylorCoeff b 200 5 P c k * d ^ k‖ ≤
      1 / 10 ^ 75 := by
  have hPos : 0 < T + 1 := by linarith only [hHeight]
  have hP' : 0 < (P : ℝ) := by linarith only [hHeight, hPanels]
  have hP : 0 < P := by exact_mod_cast hP'
  let R := 51 / (T + 1)
  have hR₀ : 0 < R := by unfold R; positivity
  have hR₁ : R ≤ 1 / 2 := (div_le_iff₀ hPos).2 (by linarith only [hHeight])
  have hScale : (768 : ℝ) ≤ 2 * (P : ℝ) * R := calc
    _ ≤ 102 * (P : ℝ) / (T + 1) := (le_div_iff₀ hPos).2 hPanels
    _ = _ := by unfold R; ring
  have hRatio : 5 / (P : ℝ) ≤ R := (div_le_iff₀ hP').2 (by linarith only [hScale])
  have hOut : (T + 1) * R = 51 := by
    unfold R
    field_simp [hPos.ne']
  have hIn : (T + 1) * (5 / (P : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hP').2 (by linarith only [hHeight, hPanels])
  have hRate : 5 / (2 * (P : ℝ) * R) ≤ 5 / 768 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hScale
  have hAllowance := quadrature_allowance_scaled (P := P)
    (by positivity : 0 ≤ 5 / (2 * (P : ℝ) * R)) hRate hOut hIn
  let w := c + d
  let density (z : ℂ) := Complex.exp z * discriminant23ClassCombinationPolynomial b 200
    (Complex.exp (-(discriminant23ThetaScale : ℂ) * Complex.exp z))
  let I := ∫ u in (0 : ℝ)..5, discriminant23ClassCombinationIntegrand b 200 w (u : ℂ)
  let Q := discriminant23ClassCombinationRefinedQuadrature b w 200 5 P
  have hHol : Differentiable ℂ density := by
    unfold density discriminant23ClassCombinationPolynomial
    fun_prop
  have hDensity (z : ℂ) (hz : |z.im| ≤ 1 / 2) : ‖density z‖ ≤ 2523 :=
    (discriminant23_classCombination_density_norm_le_box hb hz 200).trans_eq density_ceiling_200
  have hIntegral : ‖I / 2 - Q‖ ≤
      rationalFoldedMellinQuadratureAllowance 5 R P 48 T 2523 3 (1 / (4 * 10 ^ 79)) :=
    rationalFoldedMellin_quadrature_error_le hP (L := 5) (by norm_num) hRatio hR₁
      gauss24RefinedNode gauss24RefinedWeight (by norm_num)
      gauss24Refined_node_abs_le gauss24Refined_weight_abs_sum_le 48
      (fun _ hk ↦ gauss24Refined_fine_moment_error hk) density hHol hDensity hw0 hw1 hT
  have hTail := discriminant23_classCombination_integral_error hb (N := 200) (order := 144)
    (by decide) (by decide) (L := 5) (by norm_num)
    (by linarith only [hw0] : -1 ≤ w.re) (by linarith only [hw1] : w.re ≤ 2)
  have hHalf : ‖discriminant23ClassCombinationReading b w - I / 2‖ ≤
      (576 * (3 / 11 : ℝ) ^ (144 - 1 : ℕ) + 48 * Real.exp (-(5 / 4 : ℝ) * Real.exp 5)) / 2 := by
    change ‖2 * discriminant23ClassCombinationReading b w - I‖ ≤ _ at hTail
    rw [show discriminant23ClassCombinationReading b w - I / 2 =
      (2 * discriminant23ClassCombinationReading b w - I) / 2 by ring, norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right hTail (by norm_num)
  have hHalfRational := hHalf.trans (show
      (576 * (3 / 11 : ℝ) ^ (144 - 1 : ℕ) + 48 * Real.exp (-(5 / 4 : ℝ) * Real.exp 5)) / 2 ≤
        (576 * (3 / 11 : ℝ) ^ (144 - 1 : ℕ) + 48 * (3 / 8 : ℝ) ^ (185 : ℕ)) / 2 by
    gcongr
    exact radial_error_at_five_le)
  have hTaylor := discriminant23_classCombination_refined_taylor_error
    hP hb 200 (L := 5) (by norm_num) hc0 hc1 64 (by norm_num) hd
  rw [density_ceiling_200] at hTaylor
  have hModel := (norm_sub_le_norm_sub_add_norm_sub _ (I / 2) Q).trans
    (add_le_add hHalfRational (hIntegral.trans hAllowance))
  exact ((norm_sub_le_norm_sub_add_norm_sub _ Q _).trans
    (add_le_add hModel hTaylor)).trans (by norm_num [Nat.factorial])

/-- The 768-panel instance applies throughout the strip up to absolute height 101. -/
theorem discriminant23_classCombination_taylor_error_through_height101
    {b : ℝ} (hb : |b| ≤ 2) {c d : ℂ} (hc0 : 0 ≤ c.re) (hc1 : c.re ≤ 1)
    (hw0 : 0 ≤ (c + d).re) (hw1 : (c + d).re ≤ 1)
    (hT : |(c + d).im| ≤ 101) (hd : ‖d‖ ≤ 63 / 256) :
    ‖discriminant23ClassCombinationReading b (c + d) -
      ∑ k ∈ Finset.range 64,
        discriminant23ClassCombinationRefinedTaylorCoeff b 200 5 768 c k * d ^ k‖ ≤
      1 / 10 ^ 75 :=
  discriminant23_classCombination_taylor_error_with_scaled_panels (by norm_num : (101 : ℝ) ≤ 101)
    (by norm_num) hb hc0 hc1 hw0 hw1 hT hd

def discriminant23TaylorPanelCount (T : ℝ) : ℕ :=
  ⌈(128 / 17 : ℝ) * (max 101 T + 1)⌉₊

/-- For any requested finite height, the explicit panel count gives the same
absolute error target on every eligible Taylor disk in the strip. -/
theorem discriminant23_classCombination_taylor_error_at_any_height
    {T b : ℝ} (hb : |b| ≤ 2) {c d : ℂ} (hc0 : 0 ≤ c.re) (hc1 : c.re ≤ 1)
    (hw0 : 0 ≤ (c + d).re) (hw1 : (c + d).re ≤ 1)
    (hT : |(c + d).im| ≤ T) (hd : ‖d‖ ≤ 63 / 256) :
    ‖discriminant23ClassCombinationReading b (c + d) -
      ∑ k ∈ Finset.range 64, discriminant23ClassCombinationRefinedTaylorCoeff b 200 5
        (discriminant23TaylorPanelCount T) c k * d ^ k‖ ≤ 1 / 10 ^ 75 := by
  have hCount := Nat.le_ceil ((128 / 17 : ℝ) * (max 101 T + 1))
  have hPanels : 768 * (max 101 T + 1) ≤ 102 * (discriminant23TaylorPanelCount T : ℝ) := by
    unfold discriminant23TaylorPanelCount
    linarith only [hCount]
  exact discriminant23_classCombination_taylor_error_with_scaled_panels
    (le_max_left 101 T) hPanels hb hc0 hc1 hw0 hw1 (hT.trans (le_max_right 101 T)) hd

#check @discriminant23_classCombination_taylor_error_with_scaled_panels
#check @discriminant23_classCombination_taylor_error_through_height101
#check @discriminant23_classCombination_taylor_error_at_any_height
#print axioms discriminant23_classCombination_taylor_error_with_scaled_panels
#print axioms discriminant23_classCombination_taylor_error_through_height101
#print axioms discriminant23_classCombination_taylor_error_at_any_height

end
end FieldTarget
