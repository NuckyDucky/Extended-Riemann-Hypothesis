import Discriminant23ClassMellinTruncation
import Gauss24RefinedTable

namespace FieldTarget

open Complex Finset MeasureTheory Metric Set
open scoped Interval NNReal

noncomputable section

/-- Bound the density by the number of lattice positions in each retained box. -/
def discriminant23DensityCeiling (N : ℕ) : ℝ :=
  3 * (2 * (Nat.sqrt (10 * N / 9) : ℝ) + 1) ^ 2

private theorem characterThetaTerms_card_le (Q : ℤ → ℤ → ℤ) (N : ℕ) :
    (characterThetaTermsUpTo Q N).card ≤ (2 * Nat.sqrt (10 * N / 9) + 1) ^ 2 := by
  let B := Nat.sqrt (10 * N / 9)
  have hCard : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  unfold characterThetaTermsUpTo
  calc
    _ ≤ (Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).card :=
      Finset.card_filter_le _ _
    _ = _ := by rw [Finset.card_product, hCard, pow_two]

private theorem norm_exp_mul_heat_pow_le_one {z : ℂ} (hy : |z.im| ≤ 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖Complex.exp z * Complex.exp (-(discriminant23ThetaScale : ℂ) * Complex.exp z) ^ k‖ ≤ 1 := by
  let q := Complex.exp (-(discriminant23ThetaScale : ℂ) * Complex.exp z)
  have hcos : (7 / 8 : ℝ) ≤ Real.cos z.im := by
    have hs : z.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    linarith only [hs, Real.one_sub_sq_div_two_le_cos (x := z.im)]
  have hScale : (1 : ℝ) ≤ discriminant23ThetaScale * Real.cos z.im :=
    (by norm_num : (1 : ℝ) ≤ (13 / 10) * (7 / 8)).trans
      (mul_le_mul discriminant23_thetaScale_interval.1 hcos (by norm_num)
        (by linarith only [discriminant23_thetaScale_interval.1]))
  have hq : ‖q‖ ≤ Real.exp (-Real.exp z.re) := by
    unfold q
    rw [Complex.norm_exp, ← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.exp_re]
    exact Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hScale (Real.exp_nonneg z.re)])
  have hOne : ‖q‖ ≤ 1 :=
    hq.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_nonneg _)))
  have hG : ‖Complex.exp z * q‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp]
    calc
      _ ≤ Real.exp z.re * Real.exp (-Real.exp z.re) :=
        mul_le_mul_of_nonneg_left hq (Real.exp_nonneg _)
      _ ≤ Real.exp (Real.exp z.re) * Real.exp (-Real.exp z.re) :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (Real.exp z.re)])
          (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change ‖Complex.exp z * q ^ k‖ ≤ _
  have hPow : q ^ k = q * q ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [hPow, ← mul_assoc, norm_mul, norm_pow]
  exact (mul_le_mul hG (pow_le_one₀ (norm_nonneg _) hOne) (by positivity)
    zero_le_one).trans_eq (one_mul _)

theorem discriminant23_classCombination_density_norm_le_box {b : ℝ} (hb : |b| ≤ 2)
    {z : ℂ} (hy : |z.im| ≤ 1 / 2) (N : ℕ) :
    ‖Complex.exp z * discriminant23ClassCombinationPolynomial b N
      (Complex.exp (-(discriminant23ThetaScale : ℂ) * Complex.exp z))‖ ≤
      discriminant23DensityCeiling N := by
  let q := Complex.exp (-(discriminant23ThetaScale : ℂ) * Complex.exp z)
  let side := (2 * (Nat.sqrt (10 * N / 9) : ℝ) + 1) ^ 2
  have hSum (Q : ℤ → ℤ → ℤ) (hGrowth : ∀ m n, m ^ 2 + n ^ 2 ≤ 2 * Q m n) :
      ‖∑ p ∈ characterThetaTermsUpTo Q N, Complex.exp z * q ^ (Q p.1 p.2).toNat‖ ≤ side := by
    calc
      _ ≤ ∑ p ∈ characterThetaTermsUpTo Q N, ‖Complex.exp z * q ^ (Q p.1 p.2).toNat‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _p ∈ characterThetaTermsUpTo Q N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hne := (Finset.mem_filter.mp hp).2.1
        have hPos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
          by_cases hm : p.1 = 0
          · have hn : p.2 ≠ 0 := fun hn ↦ hne (Prod.ext hm hn)
            exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
          · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hm) (sq_nonneg _)
        have hQ := hGrowth p.1 p.2
        exact norm_exp_mul_heat_pow_le_one hy (by omega)
      _ ≤ side := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        dsimp only [side]
        exact_mod_cast characterThetaTerms_card_le Q N
  have hp := hSum _ discriminant23_principal_form_growth
  have ho := hSum _ discriminant23_other_form_growth
  change ‖Complex.exp z * discriminant23ClassCombinationPolynomial b N q‖ ≤ _
  rw [discriminant23ClassCombinationPolynomial, mul_add, mul_left_comm (Complex.exp z) (b : ℂ),
    Finset.mul_sum, Finset.mul_sum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hOther := mul_le_mul hb ho (norm_nonneg _) (by norm_num)
  change _ ≤ 3 * side
  linarith only [hp, hOther]

private theorem refined_integrand_norm_le {b T : ℝ} (hb : |b| ≤ 2) {w z : ℂ}
    (hlo : 0 ≤ w.re) (hhi : w.re ≤ 1) (ht : |w.im| ≤ T)
    {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2)
    (hz : z ∈ sphere (c : ℂ) s) (N : ℕ) :
    ‖discriminant23ClassCombinationIntegrand b N w z‖ ≤
      2 * discriminant23DensityCeiling N * Real.exp ((T + 1) * s) := by
  have hd := mem_sphere.mp hz
  rw [dist_eq_norm] at hd
  have hRe := (Complex.abs_re_le_norm (z - (c : ℂ))).trans_eq hd
  have hIm := (Complex.abs_im_le_norm (z - (c : ℂ))).trans_eq hd
  simp only [Complex.sub_re, Complex.ofReal_re] at hRe
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hIm
  have hLower : -s ≤ z.re := by linarith only [(abs_le.mp hRe).1, hc]
  have hPhase (v : ℂ) (hv₀ : -1 ≤ v.re) (hv₁ : v.re ≤ 0) (hvt : |v.im| ≤ T) :
      ‖Complex.exp (v * z)‖ ≤ Real.exp ((T + 1) * s) := by
    have hReal : v.re * z.re ≤ s := by
      calc
        _ ≤ v.re * (-s) := mul_le_mul_of_nonpos_left hLower hv₁
        _ = (-v.re) * s := by ring
        _ ≤ 1 * s := mul_le_mul_of_nonneg_right (by linarith only [hv₀]) hs
        _ = _ := one_mul _
    have hImag : -(v.im * z.im) ≤ T * s := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hvt hIm (abs_nonneg _) ((abs_nonneg _).trans hvt)
    rw [Complex.norm_exp, Complex.mul_re]
    exact Real.exp_le_exp.mpr (by linarith only [hReal, hImag])
  have hA := hPhase (w - 1)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith only [hlo])
    (by simp only [Complex.sub_re, Complex.one_re]; linarith only [hhi])
    (by simpa only [Complex.sub_im, Complex.one_im, sub_zero] using ht)
  have hB := hPhase (-w)
    (by simp only [Complex.neg_re]; linarith only [hhi])
    (by simp only [Complex.neg_re]; linarith only [hlo])
    (by simpa only [Complex.neg_im, abs_neg] using ht)
  rw [discriminant23ClassCombinationIntegrand, norm_mul]
  exact (mul_le_mul ((norm_add_le _ _).trans (add_le_add hA hB))
    (discriminant23_classCombination_density_norm_le_box hb (hIm.trans hs') N)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The refined composite rule with lattice cutoff N and log cutoff L. -/
def discriminant23ClassCombinationRefinedQuadrature (b : ℝ) (w : ℂ)
    (N : ℕ) (L : ℝ) (P : ℕ) : ℂ :=
  rationalCompositeRule gauss24RefinedNode gauss24RefinedWeight
    (fun u ↦ discriminant23ClassCombinationIntegrand b N w u) 0 (L / (2 * (P : ℝ))) P / 2

def discriminant23RefinedQuadratureAllowance (N : ℕ) (L : ℝ) (P : ℕ) (T : ℝ) : ℝ :=
  L / 4 * (5 * (2 * discriminant23DensityCeiling N * Real.exp ((T + 1) / 2)) *
      (L / (P : ℝ)) ^ 48 / (1 - L / (P : ℝ)) +
    4 * discriminant23DensityCeiling N * Real.exp ((T + 1) * (L / (P : ℝ))) / 10 ^ 78)

theorem discriminant23_classCombination_refined_quadrature_error {b : ℝ} (hb : |b| ≤ 2)
    {N order P : ℕ} (hOrder : 0 < order) (hCut : 18 * order + 9 ≤ 13 * (N + 1))
    (hP : 0 < P) {L : ℝ} (hL : 0 < L) (hRatio : L / (P : ℝ) ≤ 1 / 2)
    {w : ℂ} (hlo : 0 ≤ w.re) (hhi : w.re ≤ 1) {T : ℝ} (ht : |w.im| ≤ T) :
    ‖discriminant23ClassCombinationReading b w -
      discriminant23ClassCombinationRefinedQuadrature b w N L P‖ ≤
      (576 * (3 / 11 : ℝ) ^ (order - 1) + 48 * Real.exp (-(5 / 4 : ℝ) * Real.exp L)) / 2 +
        discriminant23RefinedQuadratureAllowance N L P T := by
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  let h : ℝ := L / (2 * (P : ℝ))
  have hh : 0 < h := by dsimp only [h]; positivity
  let R : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let r : ℝ≥0 := ⟨L / (P : ℝ), by positivity⟩
  have hSpan : (0 : ℝ) + 2 * (P : ℝ) * h = L := by
    dsimp only [h]
    field_simp
    exact zero_add L
  have hLength : (P : ℝ) * h = L / 2 := by linarith only [hSpan]
  have hSmall : h < (r : ℝ) := by
    change L / (2 * (P : ℝ)) < L / (P : ℝ)
    exact div_lt_div_of_pos_left hL hP' (by linarith only [hP'])
  let F : ℂ → ℂ := discriminant23ClassCombinationIntegrand b N w
  have hF : Differentiable ℂ F := by
    unfold F discriminant23ClassCombinationIntegrand discriminant23ClassCombinationPolynomial
    fun_prop
  let M := 2 * discriminant23DensityCeiling N * Real.exp ((T + 1) / 2)
  let m := 2 * discriminant23DensityCeiling N * Real.exp ((T + 1) * (L / (P : ℝ)))
  have hQ := rationalCompositeRule_twoRadius_error_le gauss24RefinedNode gauss24RefinedWeight
    (F := F) (a := 0) (h := h) (R := R) (r := r) (M := M) (mInner := m)
    (δ := 1 / 10 ^ 78) (W := 3) 48 P hh.le hSmall (NNReal.coe_le_coe.mp hRatio) (by norm_num)
    gauss24Refined_node_abs_le gauss24Refined_weight_abs_sum_le
    (fun _ hk ↦ gauss24Refined_moment_error hk) hF
    (fun c hc z hz ↦ by
      have hBound := refined_integrand_norm_le hb hlo hhi ht hc.1 R.2 (by rfl) hz N
      simpa only [F, M, R, NNReal.coe_mk, div_eq_mul_inv, one_mul] using hBound)
    (fun c hc z hz ↦ refined_integrand_norm_le hb hlo hhi ht hc.1 r.2 hRatio hz N)
  have hOut : h / (R : ℝ) = L / (P : ℝ) := by
    change (L / (2 * (P : ℝ))) / (1 / 2 : ℝ) = _
    field_simp
  have hIn : h / (r : ℝ) = 1 / 2 := by
    change (L / (2 * (P : ℝ))) / (L / (P : ℝ)) = _
    field_simp [hL.ne']
  rw [hSpan, hOut, hIn] at hQ
  let I := ∫ u in (0 : ℝ)..L, F (u : ℂ)
  let Q := rationalCompositeRule gauss24RefinedNode gauss24RefinedWeight (fun u ↦ F u) 0 h P
  have hFinite : ‖I - Q‖ ≤ 2 * discriminant23RefinedQuadratureAllowance N L P T := by
    refine hQ.trans_eq ?_
    calc
      _ = ((P : ℝ) * h) * (5 * (M * (L / (P : ℝ)) ^ 48 / (1 - L / (P : ℝ))) +
          2 * m / 10 ^ 78) := by ring
      _ = _ := by rw [hLength]; unfold discriminant23RefinedQuadratureAllowance M m; ring
  have hTail := discriminant23_classCombination_integral_error hb hOrder hCut hL.le
    (by linarith only [hlo] : -1 ≤ w.re) (by linarith only [hhi] : w.re ≤ 2)
  have hCombined := (norm_sub_le_norm_sub_add_norm_sub _ I Q).trans (add_le_add hTail hFinite)
  change ‖discriminant23ClassCombinationReading b w - Q / 2‖ ≤ _
  rw [show discriminant23ClassCombinationReading b w - Q / 2 =
    (2 * discriminant23ClassCombinationReading b w - Q) / 2 by ring, norm_div, Complex.norm_ofNat]
  linarith only [hCombined]

private theorem exp_nat_le (n : ℕ) : Real.exp (n : ℝ) ≤ (11 / 4 : ℝ) ^ n := by
  rw [show (n : ℝ) = n * (1 : ℝ) by rw [mul_one], Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith only [Real.exp_one_lt_d9]) _

private theorem radial_tail_at_five_le :
    Real.exp (-(5 / 4 : ℝ) * Real.exp 5) ≤ (3 / 8 : ℝ) ^ (125 : ℕ) := by
  have hFive : (100 : ℝ) ≤ Real.exp 5 := by
    have h := Real.sum_le_exp_of_nonneg (x := (5 : ℝ)) (by norm_num) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have hNeg : Real.exp (-1) ≤ 3 / 8 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    rw [Real.exp_neg, ← one_div, show (3 / 8 : ℝ) = 1 / (8 / 3) by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h])
  refine (Real.exp_le_exp.mpr (by linarith only [hFive] :
    -(5 / 4 : ℝ) * Real.exp 5 ≤ -125)).trans ?_
  rw [show (-125 : ℝ) = (125 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) hNeg _

theorem discriminant23_density_ceiling_oneTwentyEight : discriminant23DensityCeiling 128 = 1587 := by
  unfold discriminant23DensityCeiling
  have hLower : 11 ≤ Nat.sqrt (10 * 128 / 9) := Nat.le_sqrt'.2 (by decide)
  have hUpper : Nat.sqrt (10 * 128 / 9) < 12 := Nat.sqrt_lt'.2 (by decide)
  have hS : Nat.sqrt (10 * 128 / 9) = 11 := by omega
  rw [hS]
  norm_num

/-- 128 lattice norms and panels suffice for a 48-decimal error through
height 59. The estimate is uniform on the closed critical strip. -/
theorem discriminant23_classCombination_refined_quadrature_error_height59 {b : ℝ} (hb : |b| ≤ 2)
    {w : ℂ} (hlo : 0 ≤ w.re) (hhi : w.re ≤ 1) (ht : |w.im| ≤ 59) :
    ‖discriminant23ClassCombinationReading b w -
      discriminant23ClassCombinationRefinedQuadrature b w 128 5 128‖ ≤ 1 / 10 ^ 48 := by
  refine (discriminant23_classCombination_refined_quadrature_error hb
      (order := 92) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hlo hhi ht).trans ?_
  have hOuter := exp_nat_le 30
  have hInner := (Real.exp_le_exp.mpr (by norm_num :
    ((59 : ℝ) + 1) * (5 / 128) ≤ 3)).trans (exp_nat_le 3)
  have hTail := radial_tail_at_five_le
  unfold discriminant23RefinedQuadratureAllowance
  rw [discriminant23_density_ceiling_oneTwentyEight]
  norm_num at hOuter hInner hTail ⊢
  linarith only [hOuter, hInner, hTail]

#check @discriminant23_classCombination_refined_quadrature_error_height59
#print axioms discriminant23_classCombination_density_norm_le_box
#print axioms discriminant23_classCombination_refined_quadrature_error
#print axioms discriminant23_classCombination_refined_quadrature_error_height59

end
end FieldTarget
