import Chebyshev96ExactPanel
import Discriminant23ClassMellinRefined
import RationalFoldedMellinQuadratureBound
import RationalPanelPowerMoments

namespace FieldTarget

open Complex Finset MeasureTheory Set
open scoped Interval

noncomputable section

set_option exponentiation.threshold 1024

def discriminant23ExactPanelDensity (b : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  Complex.exp z * discriminant23ClassCombinationPolynomial b N
    (Complex.exp (-(discriminant23ThetaScale : ℂ) * Complex.exp z))

def discriminant23ClassCombinationExactPanelTaylorCoeff (b : ℝ) (N : ℕ) (L : ℝ) (P : ℕ)
    (c : ℂ) (k : ℕ) : ℂ :=
  rationalFoldedMellinTaylorCoeff chebyshev96Node chebyshev96Weight
    (fun u ↦ discriminant23ExactPanelDensity b N (u : ℂ)) L P c k

private theorem discriminant23_exact_panel_reading_error
    {P N order : ℕ} (hP : 0 < P) (hOrder : 0 < order)
    (hCut : 18 * order + 9 ≤ 13 * (N + 1))
    {L outerRadius T : ℝ} (hL : 0 < L) (hRadius : L / (P : ℝ) ≤ outerRadius)
    (hOuter : outerRadius ≤ 1 / 2) {b : ℝ} (hb : |b| ≤ 2) {w : ℂ}
    (hw₀ : 0 ≤ w.re) (hw₁ : w.re ≤ 1) (hT : |w.im| ≤ T) :
    ‖discriminant23ClassCombinationReading b w -
      rationalFoldedMellinCompositeRule chebyshev96Node chebyshev96Weight
        (fun u ↦ discriminant23ExactPanelDensity b N (u : ℂ)) L P w‖ ≤
      (576 * (3 / 11 : ℝ) ^ (order - 1) + 48 * Real.exp (-(5 / 4 : ℝ) * Real.exp L)) / 2 +
        rationalFoldedMellinQuadratureAllowance L outerRadius P 96 T
          (discriminant23DensityCeiling N) 2 0 := by
  let density := discriminant23ExactPanelDensity b N
  let I := ∫ u in (0 : ℝ)..L, discriminant23ClassCombinationIntegrand b N w (u : ℂ)
  let Q := rationalFoldedMellinCompositeRule chebyshev96Node chebyshev96Weight
    (fun u ↦ density (u : ℂ)) L P w
  have hComplex : Differentiable ℂ density := by
    unfold density discriminant23ExactPanelDensity discriminant23ClassCombinationPolynomial
    fun_prop
  have hDensity (z : ℂ) (hz : |z.im| ≤ 1 / 2) :
      ‖density z‖ ≤ discriminant23DensityCeiling N :=
    discriminant23_classCombination_density_norm_le_box hb hz N
  have hMoments (k : ℕ) (hk : k < 96) :
      |(panelMoment k : ℝ) - ∑ i, (chebyshev96Weight i : ℝ) * (chebyshev96Node i : ℝ) ^ k| ≤ 0 :=
    by rw [chebyshev96_exact_moment hk, sub_self, abs_zero]
  have hIntegral : ‖I / 2 - Q‖ ≤
      rationalFoldedMellinQuadratureAllowance L outerRadius P 96 T (discriminant23DensityCeiling N) 2 0 :=
    rationalFoldedMellin_quadrature_error_le hP hL hRadius hOuter chebyshev96Node chebyshev96Weight
      le_rfl chebyshev96_node_abs_le chebyshev96_weight_abs_sum.le 96 hMoments
      density hComplex hDensity hw₀ hw₁ hT
  have hTail := discriminant23_classCombination_integral_error hb hOrder hCut hL.le
    (by linarith only [hw₀] : -1 ≤ w.re) (by linarith only [hw₁] : w.re ≤ 2)
  have hHalf : ‖discriminant23ClassCombinationReading b w - I / 2‖ ≤
      (576 * (3 / 11 : ℝ) ^ (order - 1) + 48 * Real.exp (-(5 / 4 : ℝ) * Real.exp L)) / 2 := by
    change ‖2 * discriminant23ClassCombinationReading b w - I‖ ≤ _ at hTail
    rw [show discriminant23ClassCombinationReading b w - I / 2 =
      (2 * discriminant23ClassCombinationReading b w - I) / 2 by ring, norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right hTail (by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (I / 2) Q).trans (add_le_add hHalf hIntegral)

/-- The 96-point rational rule has no moment-rounding term. The lattice cutoff,
integration length, number of panels, and number of Taylor terms can all vary. -/
theorem discriminant23_classCombination_exact_panel_taylor_error
    {P N order K : ℕ} (hP : 0 < P) (hOrder : 0 < order)
    (hCut : 18 * order + 9 ≤ 13 * (N + 1))
    {L outerRadius T r : ℝ} (hL : 0 < L) (hRadius : L / (P : ℝ) ≤ outerRadius)
    (hOuter : outerRadius ≤ 1 / 2)
    {b : ℝ} (hb : |b| ≤ 2) {c d : ℂ} (hc₀ : 0 ≤ c.re) (hc₁ : c.re ≤ 1)
    (hw₀ : 0 ≤ (c + d).re) (hw₁ : (c + d).re ≤ 1)
    (hT : |(c + d).im| ≤ T) (hd : ‖d‖ ≤ r) (hK : L * r / (K + 1 : ℕ) ≤ 1 / 2) :
    ‖discriminant23ClassCombinationReading b (c + d) -
      ∑ k ∈ Finset.range K, discriminant23ClassCombinationExactPanelTaylorCoeff b N L P c k * d^k‖ ≤
      (576 * (3 / 11 : ℝ) ^ (order - 1) + 48 * Real.exp (-(5 / 4 : ℝ) * Real.exp L)) / 2 +
        rationalFoldedMellinQuadratureAllowance L outerRadius P 96 T
          (discriminant23DensityCeiling N) 2 0 +
        L * discriminant23DensityCeiling N * 2 * (L * r) ^ K / (K.factorial : ℝ) := by
  let density (u : ℝ) := discriminant23ExactPanelDensity b N (u : ℂ)
  let Q := rationalFoldedMellinCompositeRule chebyshev96Node chebyshev96Weight density L P (c + d)
  have hReading := discriminant23_exact_panel_reading_error hP hOrder hCut hL hRadius hOuter hb hw₀ hw₁ hT
  have hTaylor := rationalFoldedMellin_taylor_error hP hL.le
    (show 0 ≤ discriminant23DensityCeiling N by unfold discriminant23DensityCeiling; positivity)
    chebyshev96Node chebyshev96Weight chebyshev96_node_abs_le chebyshev96_weight_abs_sum.le
    density (fun u _ ↦ discriminant23_classCombination_density_norm_le_box hb (z := (u : ℂ)) (by simp) N)
    hc₀ hc₁ K hK hd
  exact (norm_sub_le_norm_sub_add_norm_sub _ Q _).trans (add_le_add hReading hTaylor)

/-- Retain the composite moment of the first omitted Taylor degree. -/
theorem discriminant23_classCombination_exact_panel_taylor_error_of_moment
    {P N order K : ℕ} (hP : 0 < P) (hOrder : 0 < order)
    (hCut : 18 * order + 9 ≤ 13 * (N + 1))
    {L outerRadius T r q : ℝ} (hL : 0 < L) (hRadius : L / (P : ℝ) ≤ outerRadius)
    (hOuter : outerRadius ≤ 1 / 2)
    {b : ℝ} (hb : |b| ≤ 2) {c d : ℂ} (hc₀ : 0 ≤ c.re) (hc₁ : c.re ≤ 1)
    (hw₀ : 0 ≤ (c + d).re) (hw₁ : (c + d).re ≤ 1)
    (hT : |(c + d).im| ≤ T) (hd : ‖d‖ ≤ r)
    (hK : K < 96) (hRatio : L * r / (K + 1 : ℕ) ≤ q) (hq : q ≤ 1 / 2) :
    ‖discriminant23ClassCombinationReading b (c + d) -
      ∑ k ∈ Finset.range K, discriminant23ClassCombinationExactPanelTaylorCoeff b N L P c k * d^k‖ ≤
      (576 * (3 / 11 : ℝ) ^ (order - 1) + 48 * Real.exp (-(5 / 4 : ℝ) * Real.exp L)) / 2 +
        rationalFoldedMellinQuadratureAllowance L outerRadius P 96 T
          (discriminant23DensityCeiling N) 2 0 +
        discriminant23DensityCeiling N * (1 + 2 * q) * L * (L * r) ^ K / ((K + 1).factorial : ℝ) := by
  let density (u : ℝ) := discriminant23ExactPanelDensity b N (u : ℂ)
  let Q := rationalFoldedMellinCompositeRule chebyshev96Node chebyshev96Weight density L P (c + d)
  have hReading := discriminant23_exact_panel_reading_error hP hOrder hCut hL hRadius hOuter hb hw₀ hw₁ hT
  have hMoment := rationalFolded_weighted_moment_eq hP chebyshev96Node chebyshev96Weight L
    (k := K) (fun _ hj ↦ chebyshev96_exact_moment (hj.trans_lt hK))
  have hTaylor := rationalFoldedMellin_taylor_error_of_moment hP hL.le
    chebyshev96Node chebyshev96Weight chebyshev96_node_abs_le chebyshev96_weight_nonneg
    density (fun u _ ↦ discriminant23_classCombination_density_norm_le_box hb (z := (u : ℂ)) (by simp) N)
    hc₀ hc₁ K hRatio hq hd hMoment
  exact (norm_sub_le_norm_sub_add_norm_sub _ Q _).trans (add_le_add hReading hTaylor)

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

private theorem exact_panel_allowance_scaled {P : ℕ} {T R : ℝ}
    (hRatio₀ : 0 ≤ 5 / (2 * (P : ℝ) * R))
    (hRatio : 5 / (2 * (P : ℝ) * R) ≤ 5 / 64)
    (hOuterExp : (T + 1) * R = 51) :
    rationalFoldedMellinQuadratureAllowance 5 R P 96 T 2523 2 0 ≤
      (5 / 4 : ℝ) * (4 * (2 * 2523 * (11 / 4 : ℝ) ^ 51 * (5 / 64 : ℝ) ^ 96 /
        (1 - 5 / 64))) := by
  have hExp : Real.exp (51 : ℝ) ≤ (11 / 4 : ℝ) ^ 51 := calc
    _ = Real.exp 1 ^ (51 : ℕ) := by
      rw [show (51 : ℝ) = (51 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith only [Real.exp_one_lt_d9]) _
  have hPow := pow_le_pow_left₀ hRatio₀ hRatio 96
  unfold rationalFoldedMellinQuadratureAllowance
  simp only [hOuterExp, mul_zero, add_zero, show (2 : ℝ) + 2 = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div₀ (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hExp (by positivity)) hPow
      (pow_nonneg hRatio₀ _) (by positivity)
  · norm_num
  · linarith only [hRatio]

/-- Keep the actual degree-64 moment with a panel count scaled to the height. -/
theorem discriminant23_classCombination_exact_panel_taylor_error_scaled_moment
    {T : ℝ} (hHeight : 101 ≤ T) {P : ℕ} (hPanels : 64 * (T + 1) ≤ 102 * (P : ℝ))
    {b : ℝ} (hb : |b| ≤ 2) {c d : ℂ} (hc₀ : 0 ≤ c.re) (hc₁ : c.re ≤ 1)
    (hw₀ : 0 ≤ (c + d).re) (hw₁ : (c + d).re ≤ 1)
    (hT : |(c + d).im| ≤ T) {r : ℝ} (hd : ‖d‖ ≤ r)
    (hTailRatio : 5 * r / 65 ≤ 1 / 32) :
    ‖discriminant23ClassCombinationReading b (c + d) -
      ∑ k ∈ Finset.range 64, discriminant23ClassCombinationExactPanelTaylorCoeff b 200 5 P c k * d^k‖ ≤
      (576 * (3 / 11 : ℝ) ^ (143 : ℕ) + 48 * (3 / 8 : ℝ) ^ (185 : ℕ)) / 2 +
        (5 / 4 : ℝ) * (4 * (2 * 2523 * (11 / 4 : ℝ) ^ (51 : ℕ) * (5 / 64 : ℝ) ^ (96 : ℕ) /
          (1 - 5 / 64))) +
        2523 * (17 / 16 : ℝ) * 5 * (5 * r) ^ (64 : ℕ) / ((65 : ℕ).factorial : ℝ) := by
  have hPos : 0 < T + 1 := by linarith only [hHeight]
  have hP' : 0 < (P : ℝ) := by linarith only [hHeight, hPanels]
  have hP : 0 < P := by exact_mod_cast hP'
  let R := 51 / (T + 1)
  have hR₀ : 0 < R := by unfold R; positivity
  have hR₁ : R ≤ 1 / 2 := (div_le_iff₀ hPos).2 (by linarith only [hHeight])
  have hScale : (64 : ℝ) ≤ 2 * (P : ℝ) * R := calc
    _ ≤ 102 * (P : ℝ) / (T + 1) := (le_div_iff₀ hPos).2 hPanels
    _ = _ := by unfold R; ring
  have hRatio : 5 / (P : ℝ) ≤ R := (div_le_iff₀ hP').2 (by linarith only [hScale])
  have hOut : (T + 1) * R = 51 := by
    unfold R
    field_simp [hPos.ne']
  have hRate : 5 / (2 * (P : ℝ) * R) ≤ 5 / 64 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hScale
  have hQuadrature := exact_panel_allowance_scaled (P := P)
    (by positivity : 0 ≤ 5 / (2 * (P : ℝ) * R)) hRate hOut
  have hC : discriminant23DensityCeiling 200 = 2523 := by
    have h : Nat.sqrt (10 * 200 / 9) = 14 := by decide +kernel
    norm_num [discriminant23DensityCeiling, h]
  have hRadial : (576 * (3 / 11 : ℝ) ^ (144 - 1 : ℕ) + 48 * Real.exp (-(5 / 4 : ℝ) * Real.exp 5)) / 2 ≤
      (576 * (3 / 11 : ℝ) ^ (144 - 1 : ℕ) + 48 * (3 / 8 : ℝ) ^ (185 : ℕ)) / 2 := by
    gcongr
    exact radial_error_at_five_le
  have hModel := discriminant23_classCombination_exact_panel_taylor_error_of_moment hP (order := 144)
    (by decide) (N := 200) (by decide) (L := 5) (by norm_num) hRatio hR₁
    hb hc₀ hc₁ hw₀ hw₁ hT hd (K := 64) (q := (1 / 32 : ℝ)) (by decide)
    (by exact_mod_cast hTailRatio) (by norm_num)
  rw [hC] at hModel
  exact (hModel.trans (add_le_add (add_le_add hRadial hQuadrature) le_rfl)).trans_eq
    (by norm_num)

/-- With the exact-moment rule, 64 panels at target height 101 suffice for
absolute error at most 10⁻⁷⁷. The panel count scales linearly above height 101. -/
theorem discriminant23_classCombination_exact_panel_taylor_error_scaled
    {T : ℝ} (hHeight : 101 ≤ T) {P : ℕ} (hPanels : 64 * (T + 1) ≤ 102 * (P : ℝ))
    {b : ℝ} (hb : |b| ≤ 2) {c d : ℂ} (hc₀ : 0 ≤ c.re) (hc₁ : c.re ≤ 1)
    (hw₀ : 0 ≤ (c + d).re) (hw₁ : (c + d).re ≤ 1)
    (hT : |(c + d).im| ≤ T) (hd : ‖d‖ ≤ 63 / 256) :
    ‖discriminant23ClassCombinationReading b (c + d) -
      ∑ k ∈ Finset.range 64, discriminant23ClassCombinationExactPanelTaylorCoeff b 200 5 P c k * d^k‖ ≤
      1 / 10 ^ 77 := by
  exact (discriminant23_classCombination_exact_panel_taylor_error_scaled_moment
    hHeight hPanels hb hc₀ hc₁ hw₀ hw₁ hT hd (by norm_num)).trans (by norm_num [Nat.factorial])

def discriminant23ExactPanelCount (T : ℝ) : ℕ :=
  ⌈(32 / 51 : ℝ) * (max 101 T + 1)⌉₊

theorem discriminant23_classCombination_exact_panel_taylor_error_at_any_height
    {T b : ℝ} (hb : |b| ≤ 2) {c d : ℂ} (hc₀ : 0 ≤ c.re) (hc₁ : c.re ≤ 1)
    (hw₀ : 0 ≤ (c + d).re) (hw₁ : (c + d).re ≤ 1)
    (hT : |(c + d).im| ≤ T) (hd : ‖d‖ ≤ 63 / 256) :
    ‖discriminant23ClassCombinationReading b (c + d) -
      ∑ k ∈ Finset.range 64, discriminant23ClassCombinationExactPanelTaylorCoeff b 200 5
        (discriminant23ExactPanelCount T) c k * d^k‖ ≤ 1 / 10 ^ 77 := by
  have hCount := Nat.le_ceil ((32 / 51 : ℝ) * (max 101 T + 1))
  have hPanels : 64 * (max 101 T + 1) ≤ 102 * (discriminant23ExactPanelCount T : ℝ) := by
    unfold discriminant23ExactPanelCount
    linarith only [hCount]
  exact discriminant23_classCombination_exact_panel_taylor_error_scaled
    (le_max_left 101 T) hPanels hb hc₀ hc₁ hw₀ hw₁ (hT.trans (le_max_right 101 T)) hd

#check @discriminant23_classCombination_exact_panel_taylor_error
#check @discriminant23_classCombination_exact_panel_taylor_error_at_any_height
#print axioms discriminant23_classCombination_exact_panel_taylor_error
#print axioms discriminant23_classCombination_exact_panel_taylor_error_of_moment
#print axioms discriminant23_classCombination_exact_panel_taylor_error_scaled_moment
#print axioms discriminant23_classCombination_exact_panel_taylor_error_scaled
#print axioms discriminant23_classCombination_exact_panel_taylor_error_at_any_height

end
end FieldTarget
