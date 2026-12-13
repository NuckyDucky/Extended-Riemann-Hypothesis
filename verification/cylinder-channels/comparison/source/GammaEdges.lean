import DedekindMixedTheta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

namespace FieldTarget
open DedekindZetaZeroFree.AbelianQuotient NumberField.InfinitePlace
open scoped ComplexConjugate
-- Euler integral and reflection estimates adapted from GaussianVaughanGammaStrip.
open Complex MeasureTheory Set

private theorem gamma_norm_le_real {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hx),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp

private theorem norm_sin_le_exp_abs_im (s : ℂ) :
    ‖Complex.sin s‖ ≤ Real.exp |s.im| := by
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, norm_ofNat]
  have h₁ : ‖Complex.exp (-s * I)‖ ≤ Real.exp |s.im| := by
    rw [Complex.norm_exp]
    simpa [mul_re] using Real.exp_le_exp.mpr (le_abs_self s.im)
  have h₂ : ‖Complex.exp (s * I)‖ ≤ Real.exp |s.im| := by
    rw [Complex.norm_exp]
    simpa [mul_re] using Real.exp_le_exp.mpr (neg_le_abs s.im)
  linarith [norm_sub_le (Complex.exp (-s * I)) (Complex.exp (s * I))]

/-- Reflected Gamma gives an exponential growth envelope for the reciprocal
across the strip used to control the entire uncompleted Gaussian factor. -/
private theorem inv_gamma_bound_on_strip :
    ∃ C > 0, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖(Complex.Gamma s)⁻¹‖ ≤ C * Real.exp (Real.pi * |s.im|) := by
  let B := max (Real.Gamma 2) (Real.Gamma 5)
  have hB : 0 < B := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2)).trans_le (le_max_left _ _)
  refine ⟨B / Real.pi, div_pos hB Real.pi_pos, fun s hs₁ hs₂ ht => ?_⟩
  let u := s - 3
  let g := Complex.Gamma (4 - s)
  let S := Complex.sin ((Real.pi : ℂ) * u)
  have him : s.im ≠ 0 := by intro h; rw [h, abs_zero] at ht; norm_num at ht
  have hnon (r : ℝ) : s - (r : ℂ) ≠ 0 := by
    intro h
    apply him
    simpa using congrArg Complex.im h
  have hγ : Complex.Gamma u ≠ 0 :=
    Complex.Gamma_ne_zero (fun n h => him (by simpa [u, sub_im] using congrArg Complex.im h))
  have hg : ‖g‖ ≤ B := by
    have hre : (4 - s).re = 4 - s.re := by simp [sub_re]
    apply (gamma_norm_le_real (by rw [hre]; linarith)).trans
    exact Real.convexOn_Gamma.le_max_of_mem_Icc (by norm_num) (by norm_num)
      ⟨by rw [hre]; linarith, by rw [hre]; linarith⟩
  have hgn : g ≠ 0 := Complex.Gamma_ne_zero fun n h => by
    have he := congrArg Complex.re h
    simp [sub_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hreflect : Complex.Gamma u * g = (Real.pi : ℂ) / S := by
    have hu : 1 - u = 4 - s := by dsimp [u]; ring
    simpa only [g, S, hu] using Complex.Gamma_mul_Gamma_one_sub u
  have hS : S ≠ 0 := by
    intro h
    rw [h, div_zero] at hreflect
    exact mul_ne_zero hγ hgn hreflect
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hinv : (Complex.Gamma u)⁻¹ = g * S / (Real.pi : ℂ) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_div_assoc, ← mul_assoc, hreflect, div_mul_cancel₀ _ hS, div_self hπ]
  have hSbd : ‖S‖ ≤ Real.exp (Real.pi * |s.im|) := by
    dsimp only [S]
    have he : |((Real.pi : ℂ) * u).im| = Real.pi * |s.im| := by
      simp [mul_im, u, sub_im, abs_mul, abs_of_pos Real.pi_pos]
    simpa only [he] using norm_sin_le_exp_abs_im ((Real.pi : ℂ) * u)
  have huBd : ‖(Complex.Gamma u)⁻¹‖ ≤ B / Real.pi * Real.exp (Real.pi * |s.im|) := by
    rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc
      _ ≤ B * Real.exp (Real.pi * |s.im|) / Real.pi :=
        div_le_div_of_nonneg_right (mul_le_mul hg hSbd (norm_nonneg S) hB.le) Real.pi_pos.le
      _ = _ := by ring
  have hstep (r : ℝ) : Complex.Gamma (s - (r : ℂ) + 1) =
      (s - (r : ℂ)) * Complex.Gamma (s - (r : ℂ)) :=
    Complex.Gamma_add_one _ (hnon r)
  have h₁ : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa using hstep 1
  have h₂ : Complex.Gamma (s - 1) = (s - 2) * Complex.Gamma (s - 2) := by
    simpa only [Complex.ofReal_ofNat, show s - 2 + 1 = s - 1 by ring] using hstep 2
  have h₃ : Complex.Gamma (s - 2) = (s - 3) * Complex.Gamma u := by
    simpa only [Complex.ofReal_ofNat, show s - 3 + 1 = s - 2 by ring, u] using hstep 3
  have hlow (r : ℝ) : 1 ≤ ‖s - (r : ℂ)‖ := ht.trans (by
    simpa only [sub_im, ofReal_im, sub_zero] using Complex.abs_im_le_norm (s - (r : ℂ)))
  rw [h₁, h₂, h₃]
  simp only [mul_inv, norm_mul]
  refine le_trans ?_ huBd
  have h₁' : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using hlow 1)
  have h₂' : ‖(s - 2)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using hlow 2)
  have h₃' : ‖(s - 3)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using hlow 3)
  calc
    _ ≤ 1 * (1 * (1 * ‖(Complex.Gamma u)⁻¹‖)) := by gcongr
    _ = _ := by simp
variable (K : Type) [Field K] [NumberField K]

private theorem discr_pow_norm (u : ℂ) :
    ‖(((|NumberField.discr K| : ℤ) : ℂ) ^ u)‖ =
      ((|NumberField.discr K| : ℤ) : ℝ) ^ u.re := by
  have h : (0 : ℝ) < ((|NumberField.discr K| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  simpa only [Complex.ofReal_intCast] using Complex.norm_cpow_eq_rpow_re_of_pos h u

private theorem step_norm (a w : ℂ) :
    ‖a * w / 2 / (Real.pi : ℂ)‖ ≤ ‖a‖ * ‖w‖ := by
  rw [norm_div, norm_div, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)).trans
    (div_le_self (by positivity) (by norm_num))

private theorem cancel_norm (a b : ℂ) (x : ℝ) (hx : 0 ≤ x)
    (h : ‖b‖ ≤ ‖a‖ * x) : ‖a⁻¹‖ * ‖b‖ ≤ x := by
  rw [norm_inv]
  by_cases ha : a = 0
  · simpa [ha] using hx
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖a‖⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ha) _)

theorem gamma_ratio_left_edge :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ z : ℂ, z.re = -1 / 2 →
      ‖zetaGammaReciprocal K z * dedekindGammaFactor K (1 - z)‖ ≤ A * ‖z + 2‖ ^ d := by
  let D : ℝ := (|NumberField.discr K| : ℤ)
  have hD : 0 < D := by
    unfold D
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  refine ⟨D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ), by positivity,
    nrRealPlaces K + 2 * nrComplexPlaces K, fun z hz => ?_⟩
  have h0 : z ≠ 0 := by intro h; simp [h] at hz; norm_num at hz
  have h1 : z + 1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [hz] at he
  have he : 1 - z = conj (z + 2) := by apply Complex.ext <;> norm_num [hz]
  have ha : ‖z‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num [hz]
  have hb : ‖z + 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num [hz]
  have hr : ‖(Gammaℝ z)⁻¹‖ * ‖Gammaℝ (1 - z)‖ ≤ ‖z + 2‖ := by
    apply cancel_norm _ _ _ (norm_nonneg _)
    rw [he, Gammaℝ_conj, norm_conj, Gammaℝ_add_two h0]
    exact (step_norm _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have hc : ‖(Gammaℂ z)⁻¹‖ * ‖Gammaℂ (1 - z)‖ ≤ ‖z + 2‖ ^ 2 := by
    apply cancel_norm _ _ _ (by positivity)
    rw [he, Gammaℂ_conj, norm_conj, show z + 2 = z + 1 + 1 by ring,
      Gammaℂ_add_one h1, Gammaℂ_add_one h0]
    refine (step_norm _ _).trans ?_
    rw [show z + 1 + 1 = z + 2 by ring, sq, ← mul_assoc]
    exact mul_le_mul ((step_norm _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
      hb (norm_nonneg _) (by positivity)
  simp only [zetaGammaReciprocal, dedekindGammaFactor, norm_mul, norm_pow, discr_pow_norm,
    show (-z / 2).re = 1 / 4 by rw [div_ofNat_re, neg_re, hz]; norm_num,
    show ((1 - z) / 2).re = 3 / 4 by rw [div_ofNat_re, sub_re, one_re, hz]; norm_num]
  rw [pow_add, pow_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hr (nrRealPlaces K))
      (pow_le_pow_left₀ (by positivity) hc (nrComplexPlaces K)) (by positivity) (by positivity))
    (by positivity))
  unfold D
  simp only [mul_pow]
  ac_rfl


theorem gamma_reciprocal_strip :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ,
      -1 / 2 ≤ z.re → z.re ≤ 3 / 2 → 2 ≤ |z.im| →
      ‖zetaGammaReciprocal K z‖ ≤ A * Real.exp (B * |z.im|) := by
  obtain ⟨C, hC, h⟩ := inv_gamma_bound_on_strip
  let D : ℝ := (|NumberField.discr K| : ℤ)
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast Int.add_one_le_of_lt (abs_pos.mpr (NumberField.discr_ne_zero K))
  have hp := (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
  let P := 2 * Real.pi
  have hP : 1 ≤ P := by unfold P; linarith
  have hP' : 0 < P := by linarith
  have hD' : 0 < D := by linarith
  refine ⟨D * (Real.pi * C) ^ nrRealPlaces K *
    (P ^ 2 * C) ^ nrComplexPlaces K, by positivity,
    ((nrRealPlaces K : ℝ) + nrComplexPlaces K) * Real.pi, by positivity,
    fun z hl hu ht => ?_⟩
  let E := Real.exp (Real.pi * |z.im|)
  have hd : ‖(((|NumberField.discr K| : ℤ) : ℂ) ^ (-z / 2))‖ ≤ D := by
    rw [discr_pow_norm]
    exact (Real.rpow_le_rpow_of_exponent_le hD
      (show (-z / 2).re ≤ 1 by rw [div_ofNat_re, neg_re]; linarith)).trans_eq (Real.rpow_one _)
  have hr : ‖(Gammaℝ z)⁻¹‖ ≤ Real.pi * C * E := by
    have he : |(z / 2).im| = |z.im| / 2 := by rw [div_ofNat_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hg := h (z / 2) (by rw [div_ofNat_re]; linarith) (by rw [div_ofNat_re]; linarith)
      (by rw [he]; linarith)
    have hg' : ‖(Gamma (z / 2))⁻¹‖ ≤ C * E := by
      apply hg.trans
      unfold E
      rw [he]
      gcongr
      linarith
    rw [Gammaℝ, mul_inv, norm_mul, ← cpow_neg, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      mul_assoc Real.pi C E]
    exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hp
      (show (-(-z / 2)).re ≤ 1 by rw [neg_re, div_ofNat_re, neg_re]; linarith)).trans_eq
      (Real.rpow_one _)) hg' (norm_nonneg _) Real.pi_pos.le
  have hc : ‖(Gammaℂ z)⁻¹‖ ≤ P ^ 2 * C * E := by
    have hg : ‖(Gamma z)⁻¹‖ ≤ C * E := h z (by linarith) (by linarith) (by linarith)
    rw [Gammaℂ, mul_inv, mul_inv, norm_mul, norm_mul, norm_inv, norm_ofNat,
      ← cpow_neg, neg_neg, show (2 : ℂ) * Real.pi = (P : ℂ) by simp [P],
      norm_cpow_eq_rpow_re_of_pos hP', mul_assoc (P ^ 2) C E]
    have hx : P ^ z.re ≤ P ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le hP (show z.re ≤ (2 : ℕ) by norm_num; linarith)).trans_eq
        (Real.rpow_natCast _ _)
    exact mul_le_mul ((mul_le_of_le_one_left (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)).trans hx)
      hg (norm_nonneg _) (by positivity)
  rw [zetaGammaReciprocal, norm_mul, norm_mul, norm_pow, norm_pow]
  refine le_trans (mul_le_mul (mul_le_mul hd
    (pow_le_pow_left₀ (norm_nonneg _) hr (nrRealPlaces K)) (by positivity) hD'.le)
    (pow_le_pow_left₀ (norm_nonneg _) hc (nrComplexPlaces K)) (by positivity) (by positivity)) ?_
  unfold E
  rw [mul_assoc _ Real.pi |z.im|, add_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  simp only [mul_pow]
  exact le_of_eq (by ring)

#print axioms FieldTarget.gamma_ratio_left_edge
#print axioms FieldTarget.gamma_reciprocal_strip
end FieldTarget


