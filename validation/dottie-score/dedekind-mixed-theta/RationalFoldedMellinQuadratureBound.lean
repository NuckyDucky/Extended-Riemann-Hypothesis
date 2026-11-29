import RationalFoldedMellinTaylor

namespace FieldTarget

open Complex Finset MeasureTheory Metric Set
open scoped Interval NNReal

noncomputable section

def foldedMellinLogIntegrand (density : ℂ → ℂ) (w z : ℂ) : ℂ :=
  (Complex.exp ((w - 1) * z) + Complex.exp (-w * z)) * density z

private theorem norm_exp_mul_le_on_box {v z : ℂ} {r T : ℝ} (hr : 0 ≤ r)
    (hv₀ : -1 ≤ v.re) (hv₁ : v.re ≤ 0) (hvi : |v.im| ≤ T)
    (hz₀ : -r ≤ z.re) (hzi : |z.im| ≤ r) :
    ‖Complex.exp (v * z)‖ ≤ Real.exp ((T + 1) * r) := by
  have hRe := (mul_le_mul_of_nonpos_left hz₀ hv₁).trans
    (mul_le_mul_of_nonpos_right hv₀ (neg_nonpos.mpr hr))
  have hIm := mul_le_mul hvi hzi (abs_nonneg _) ((abs_nonneg _).trans hvi)
  have hNeg := neg_le_abs (v.im * z.im)
  rw [abs_mul] at hNeg
  rw [Complex.norm_exp, Complex.mul_re]
  exact Real.exp_le_exp.mpr (by nlinarith only [hRe, hIm, hNeg])

private theorem norm_foldedMellinLogIntegrand_le {density : ℂ → ℂ} {w z : ℂ} {x r T C : ℝ}
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (hz : z ∈ sphere (x : ℂ) r)
    (hlo : 0 ≤ w.re) (hhi : w.re ≤ 1) (ht : |w.im| ≤ T)
    (hDensity : ∀ y : ℂ, |y.im| ≤ 1 / 2 → ‖density y‖ ≤ C) :
    ‖foldedMellinLogIntegrand density w z‖ ≤ 2 * C * Real.exp ((T + 1) * r) := by
  have hdist : ‖z - (x : ℂ)‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hz
  have hre := (Complex.abs_re_le_norm (z - (x : ℂ))).trans_eq hdist
  have him := (Complex.abs_im_le_norm (z - (x : ℂ))).trans_eq hdist
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
  have hRe : -r ≤ z.re := by linarith only [(abs_le.mp hre).1, hx]
  have hD := hDensity z (him.trans hr')
  have hOne := norm_exp_mul_le_on_box (v := w - 1) hr
    (by simp only [Complex.sub_re, Complex.one_re]; linarith only [hlo])
    (by simp only [Complex.sub_re, Complex.one_re]; linarith only [hhi])
    (by simpa only [Complex.sub_im, Complex.one_im, sub_zero] using ht) hRe him
  have hTwo := norm_exp_mul_le_on_box (v := -w) hr
    (by simp only [Complex.neg_re]; linarith only [hhi])
    (by simpa only [Complex.neg_re, neg_nonpos] using hlo)
    (by simpa only [Complex.neg_im, abs_neg] using ht) hRe him
  have hPhases : ‖Complex.exp ((w - 1) * z) + Complex.exp (-w * z)‖ ≤
      2 * Real.exp ((T + 1) * r) := by
    exact (norm_add_le _ _).trans ((add_le_add hOne hTwo).trans_eq (by ring))
  rw [foldedMellinLogIntegrand, norm_mul]
  exact (mul_le_mul hPhases hD (norm_nonneg _) (by positivity)).trans_eq (by ring)

def rationalFoldedMellinQuadratureAllowance (L outerRadius : ℝ) (P n : ℕ)
    (T C W δ : ℝ) : ℝ :=
  let ratio := L / (2 * (P : ℝ) * outerRadius)
  L / 4 * ((2 + W) * (2 * C * Real.exp ((T + 1) * outerRadius) * ratio ^ n /
      (1 - ratio)) + 4 * C * Real.exp ((T + 1) * (L / (P : ℝ))) * δ)

/-- The two-radius quadrature bound for any holomorphic density bounded in
the logarithmic integration strip. The moment precision is a parameter. -/
theorem rationalFoldedMellin_quadrature_error_le {m P : ℕ} (hP : 0 < P)
    {L outerRadius : ℝ} (hL : 0 < L) (hRatio : L / (P : ℝ) ≤ outerRadius)
    (hOuter : outerRadius ≤ 1 / 2)
    (nodes weights : Fin m → ℚ) {δ W : ℝ} (hδ : 0 ≤ δ)
    (hNodes : ∀ i, |(nodes i : ℝ)| ≤ 1)
    (hWeights : (∑ i, |(weights i : ℝ)|) ≤ W)
    (n : ℕ) (hMoments : ∀ k < n,
      |(panelMoment k : ℝ) - ∑ i, (weights i : ℝ) * (nodes i : ℝ) ^ k| ≤ δ)
    (density : ℂ → ℂ) (hHol : Differentiable ℂ density)
    {C : ℝ} (hDensity : ∀ z : ℂ, |z.im| ≤ 1 / 2 → ‖density z‖ ≤ C)
    {w : ℂ} (hlo : 0 ≤ w.re) (hhi : w.re ≤ 1) {T : ℝ} (ht : |w.im| ≤ T) :
    ‖(∫ u in (0 : ℝ)..L, foldedMellinLogIntegrand density w (u : ℂ)) / 2 -
      rationalFoldedMellinCompositeRule nodes weights (fun u ↦ density (u : ℂ)) L P w‖ ≤
      rationalFoldedMellinQuadratureAllowance L outerRadius P n T C W δ := by
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  have hR : 0 < outerRadius := (div_pos hL hP').trans_le hRatio
  let h := L / (2 * (P : ℝ))
  let R : ℝ≥0 := ⟨outerRadius, hR.le⟩
  let r : ℝ≥0 := ⟨L / (P : ℝ), by positivity⟩
  let F := foldedMellinLogIntegrand density w
  let large := 2 * C * Real.exp ((T + 1) * outerRadius)
  let small := 2 * C * Real.exp ((T + 1) * (L / (P : ℝ)))
  have hF : Differentiable ℂ F := by unfold F foldedMellinLogIntegrand; fun_prop
  have hSpan : (0 : ℝ) + 2 * (P : ℝ) * h = L := by
    rw [zero_add]
    dsimp only [h]
    field_simp
  have hLength : (P : ℝ) * h = L / 2 := by linarith only [hSpan]
  have hSmall : h < (r : ℝ) := div_lt_div_of_pos_left hL hP' (by linarith only [hP'])
  have hQ := rationalCompositeRule_twoRadius_error_le nodes weights
    (F := F) (a := 0) (h := h) (R := R) (r := r) (M := large) (mInner := small)
    (δ := δ) (W := W) n P (by dsimp only [h]; positivity) hSmall
    (NNReal.coe_le_coe.mp hRatio) hδ hNodes hWeights hMoments hF
    (fun x hx z hz ↦
      norm_foldedMellinLogIntegrand_le hx.1 hR.le hOuter hz hlo hhi ht hDensity)
    (fun x hx z hz ↦
      norm_foldedMellinLogIntegrand_le hx.1 r.2 (hRatio.trans hOuter) hz hlo hhi ht hDensity)
  have hOut : h / (R : ℝ) = L / (2 * (P : ℝ) * outerRadius) := by
    change (L / (2 * (P : ℝ))) / outerRadius = _
    rw [div_div]
  have hIn : h / (r : ℝ) = 1 / 2 := by
    change (L / (2 * (P : ℝ))) / (L / (P : ℝ)) = _
    field_simp [hL.ne']
  rw [hSpan, hOut, hIn] at hQ
  let I := ∫ u in (0 : ℝ)..L, F (u : ℂ)
  let Q := rationalCompositeRule nodes weights (fun u ↦ F (u : ℂ)) 0 h P
  let ratio := L / (2 * (P : ℝ) * outerRadius)
  have hBound : ‖I - Q‖ ≤ 2 * rationalFoldedMellinQuadratureAllowance L outerRadius P n T C W δ := by
    refine hQ.trans_eq ?_
    calc
      _ = ((P : ℝ) * h) * ((2 + W) * (large * ratio ^ n / (1 - ratio)) + 2 * small * δ) := by
        dsimp only [ratio]
        ring
      _ = _ := by
        rw [hLength]
        unfold rationalFoldedMellinQuadratureAllowance large small ratio
        ring
  change ‖I / 2 - Q / 2‖ ≤ _
  rw [← sub_div, norm_div, Complex.norm_ofNat]
  linarith only [hBound]

#print axioms rationalFoldedMellin_quadrature_error_le

end
end FieldTarget
