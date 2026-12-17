import SquareGamma
import LiuPrimeRight

/-! The Euler series gives one uniform upper bound to the right of 2.
The lower bound on the real axis is the zero-frequency case of our
prime-ideal 3,4,1 inequality. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Complex NumberField MeasureTheory Set
open DedekindZetaZeroFree.AbelianQuotient DedekindZetaZeroFree.Odlyzko

theorem gamma_vertical (s : ℂ) (hs : 0 < s.re) :
    ‖Gamma s‖ ≤ ‖Gamma (s.re:ℂ)‖ := by
  rw [Complex.Gamma_eq_integral hs,Complex.GammaIntegral,
    Gamma_ofReal,Complex.norm_of_nonneg (Real.Gamma_pos_of_pos hs).le,
    Real.Gamma_eq_integral hs]
  refine norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hs) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos ht,sub_re,one_re]

theorem real_place_vertical (s : ℂ) (hs : 0 < s.re) :
    ‖Gammaℝ s‖ ≤ ‖Gammaℝ (s.re:ℂ)‖ := by
  have hp : 0 < (s/2).re := by simpa using half_pos hs
  have he := gamma_vertical (s/2) hp
  rw [Gammaℝ_def,Gammaℝ_def,norm_mul,norm_mul,
    norm_cpow_eq_rpow_re_of_pos Real.pi_pos,norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re, ofReal_div, ofReal_ofNat] at he ⊢
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem complex_place_vertical (s : ℂ) (hs : 0 < s.re) :
    ‖Gammaℂ s‖ ≤ ‖Gammaℂ (s.re:ℂ)‖ := by
  have ht : 0 < (s+1).re := by simpa using (show 0 < s.re + 1 by linarith)
  have h := real_place_vertical (s+1) ht
  simp only [add_re,one_re,ofReal_add,ofReal_one] at h
  rw [← Gammaℝ_mul_Gammaℝ_add_one,← Gammaℝ_mul_Gammaℝ_add_one,norm_mul,norm_mul]
  exact mul_le_mul (real_place_vertical s hs) h (norm_nonneg _) (norm_nonneg _)

variable (K : Type) [Field K] [NumberField K]

theorem gamma_factor_vertical (s : ℂ) (hs : 0 < s.re) :
    ‖zetaGammaFactor K s‖ ≤ ‖zetaGammaFactor K (s.re:ℂ)‖ := by
  have hd : (0:ℝ) < ((|discr K| : ℤ):ℝ) := by exact_mod_cast abs_pos.mpr (discr_ne_zero K)
  have he : ‖((|discr K| : ℤ):ℂ)^(s/2)‖ =
      ‖((|discr K| : ℤ):ℂ)^((s.re:ℂ)/2)‖ := by
    rw [← Complex.ofReal_intCast,norm_cpow_eq_rpow_re_of_pos hd,
      norm_cpow_eq_rpow_re_of_pos hd]
    simp
  simp only [zetaGammaFactor,norm_mul,norm_pow,he]
  have h1 := real_place_vertical s hs
  have h2 := complex_place_vertical s hs
  gcongr

theorem gamma_edge {s : ℂ} {n : ℕ} (hn : 1 ≤ n) (he : s.re = 2*n) :
    ‖zetaGammaFactor K s‖ ≤ G K n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  simpa only [G,he,ofReal_mul,ofReal_ofNat,ofReal_natCast] using
    gamma_factor_vertical K s (by linarith)

theorem zeta_upper :
    ∃ H : ℝ, 0 < H ∧ ∀ z : ℂ, 2 ≤ z.re → ‖dedekindZeta K z‖ ≤ H := by
  let c := fun n => (idealNormCount K n : ℂ)
  have hm : Summable (fun n => ‖LSeries.term c 2 n‖) :=
    (hasSum_dedekindZeta K (s:=2) (by norm_num)).summable.norm
  refine ⟨(∑' n, ‖LSeries.term c 2 n‖)+1,
    add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => norm_nonneg _) one_pos,?_⟩
  intro z hz
  have ha := hasSum_dedekindZeta K (s:=z) (by linarith)
  rw [← ha.tsum_eq]
  exact (norm_tsum_le_tsum_norm ha.summable.norm).trans
    ((ha.summable.norm.tsum_le_tsum
      (LSeries.norm_term_le_of_re_le_re c (s:=2) (s':=z) (by simpa using hz)) hm).trans
      (le_add_of_nonneg_right zero_le_one))

theorem zeta_lower (x : ℝ) (hx : 1 < x) : 1 ≤ ‖dedekindZeta K x‖ := by
  have h := PrimeEdge.zeta_product K hx (t:=0) (by simp)
  simp only [mul_zero,add_zero,norm_pow,← pow_add,← pow_succ] at h
  by_contra! hh
  exact (not_lt_of_ge h) (pow_lt_one₀ (norm_nonneg _) hh (by decide))

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.gamma_edge
#print axioms FieldTarget.NewtonReview.SquareTest.zeta_upper
#print axioms FieldTarget.NewtonReview.SquareTest.zeta_lower
