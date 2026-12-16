import LiuMomentInterpolation
import DottieSharpCircleMoments

/-! Apply the Chebyshev interpolant to the original factorial-divided signed
moments. The factors 32^j are the normalization already used for integer scores.
These bounds concern the raw finite polynomials. -/

open Finset Polynomial
open scoped ComplexConjugate

namespace QuarticModel.LiuMoments
noncomputable section

open SuperZeta.StirlingCorrection
open private signedTerm signedTerm_shift signedTerm_norm from DottieSignedMoments
open private dottie_sharp_reflected_offset from DottieSharpCircleMoments

/-- The existing signed moment, divided by 32^j before storing it. -/
def normalized (a : ℕ → ℤ) (N : ℕ) (s : ℂ) (j : ℕ) : ℂ :=
  signedMoment a N s j / 32^j

/-- The change of basis restores the signed factorial and the power of 32. -/
def weight (h : ℝ) (K : ℕ) (d : ℂ) (j : ℕ) : ℂ :=
  (-32)^j * (j.factorial * (interpolant h K (-d)).coeff j)

/-- K moments at the single unshifted center s. -/
def reading (h : ℝ) (K : ℕ) (a : ℕ → ℤ) (N : ℕ) (s d : ℂ) : ℂ :=
  ∑ j ∈ range K, normalized a N s j * weight h K d j

theorem reading_eq {h : ℝ} (hh : 0 < h) {K : ℕ} (hK : 0 < K)
    (a : ℕ → ℤ) (N : ℕ) (s d : ℂ) :
    reading h K a N s d =
      ∑ n ∈ range N, signedTerm a s n *
        (interpolant h K (-d)).eval ((Real.log (n+1):ℝ):ℂ) := by
  have hp : (interpolant h K (-d)).natDegree < K := by
    by_cases hz : interpolant h K (-d) = 0
    · rwa [hz, natDegree_zero]
    exact (natDegree_lt_iff_degree_lt hz).mpr (degree_interpolant hh K _)
  simp only [reading, normalized, signedMoment, sum_div, sum_mul, eval_eq_sum_range' hp,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro j _
  have hf : (j.factorial:ℂ) ≠ 0 := by positivity
  have hz : ((32:ℂ)^j) ≠ 0 := by positivity
  have he : ∀ x : ℂ, (-x)^j * (-32:ℂ)^j = x^j * 32^j := by
    intro x
    rw [← mul_pow, neg_mul_neg, mul_pow]
  rw [weight, Complex.ofReal_neg]
  generalize signedTerm a s n = b
  generalize (interpolant h K (-d)).coeff j = c
  generalize ((Real.log (n+1):ℝ):ℂ) = x
  calc
    _ = b * ((-x)^j * (-32:ℂ)^j) / 32^j * c := by field_simp
    _ = _ := by rw [he]; field_simp

private theorem log_mem {N n : ℕ} (hn : n ∈ range N) {h : ℝ}
    (hlog : Real.log N ≤ 2*h) : Real.log (n+1) ∈ Set.Icc 0 (2*h) := by
  have hnN : (n+1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hn)
  exact ⟨Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]),
    (Real.log_le_log (by positivity) hnN).trans hlog⟩

/-- The exponential interpolation estimate summed against arbitrary signed
Dirichlet coefficients, at any complex center with the stated absolute mass. -/
theorem reading_error {h : ℝ} (hh : 0 < h) {K : ℕ} (hK : 0 < K)
    {a : ℕ → ℤ} {N : ℕ} {s d : ℂ} {M A : ℝ}
    (hlog : Real.log N ≤ 2*h) (hm : (∑ n ∈ range N, ‖signedTerm a s n‖) ≤ M)
    (hb : ∀ t ∈ Set.Icc 0 (2*h), ‖Complex.exp (-d*t)‖ ≤ A) :
    ‖signedDirichletPolynomial a N (s+d) - reading h K a N s d‖ ≤
       M * (A * (h * ‖d‖)^K / (2^(K-1) * K.factorial)) := by
  have hA := (norm_nonneg _).trans (hb 0 ⟨le_rfl, by positivity⟩)
  rw [reading_eq hh hK, signedDirichletPolynomial, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro n hn
  rw [signedTerm_shift, Complex.ofReal_neg, mul_neg, ← neg_mul, ← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [norm_neg] using interpolant_error hh K (-d) hb (log_mem hn hlog)

/-- The 14-moment reconstruction suggested by the step size on p. 154.
The bound assumes the line mass. It requires moments at the local center. -/
theorem local_fourteen {a : ℕ → ℤ} {s d : ℂ}
    (hm : (∑ n ∈ range (2^38), ‖signedTerm a s n‖) ≤ 50)
    (hvertical : d.re = 0) (hd : ‖d‖ ≤ 1/128) :
    ‖signedDirichletPolynomial a (2^38) (s+d) -
      reading (27/2) 14 a (2^38) s d‖ < 148/10^29 := by
  have hlog : Real.log ((2^38 : ℕ):ℝ) ≤ 2*(27/2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hb : ∀ t ∈ Set.Icc (0:ℝ) (2*(27/2)), ‖Complex.exp (-d*t)‖ ≤ 1 := by
    intro t _
    simp [Complex.norm_exp, Complex.mul_re, hvertical]
  have he := reading_error (by norm_num) (by norm_num : 0 < 14) hlog hm hb
  refine he.trans_lt ?_
  calc
    _ ≤ (50:ℝ) * (1 * (27/2 * (1/128))^14 / (2^(14-1:ℕ) * (14:ℕ).factorial)) := by
        gcongr
    _ < _ := by norm_num [Nat.factorial]

theorem archived_log : Real.log (dottiePrefixEnd:ℝ) ≤ 2*11 := by
  have hN : (dottiePrefixEnd:ℝ) ≤ (2:ℝ)^31 := by norm_num [dottiePrefixEnd]
  refine (Real.log_le_log (by norm_num [dottiePrefixEnd]) hN).trans ?_
  rw [Real.log_pow]
  norm_num
  linarith only [Real.log_two_lt_d9]

theorem archived_mass :
    (∑ n ∈ range dottiePrefixEnd, ‖signedTerm archivedLatticeCoeff dottieSharpCenter n‖) ≤
      76000 := by
  have hs : dottieSharpCenter.re = 1/2 := by norm_num [dottieSharpCenter, Complex.mul_re]
  simp_rw [signedTerm_norm hs]
  have ht := archivedMomentMass_le_two_sqrt dottiePrefixEnd
  rw [show dottiePrefixEnd.sqrt = 37984 by decide +kernel] at ht
  exact ht.trans (by norm_num)

theorem archived_exp {d : ℂ} (hd : ‖d‖ ≤ 67/2048) :
    ∀ t ∈ Set.Icc (0:ℝ) (2*11), ‖Complex.exp (-d*t)‖ ≤ 2054/1000 := by
  intro t ht
  rw [Complex.norm_exp]
  have h : (-d*(t:ℂ)).re ≤ 67/2048 * (2*11) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_mul hd ht.2 ht.1 (by norm_num)
  refine (Real.exp_le_exp.mpr h).trans ?_
  refine (Real.exp_bound' (by norm_num : 0 ≤ (67:ℝ)/2048 * (2*11))
    (by norm_num) (by norm_num : 0 < 5)).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

/-- The explicit twelve-moment raw truncation bound on the whole archived disk. -/
theorem archived_twelve {d : ℂ} (hd : ‖d‖ ≤ 67/2048) :
    ‖signedDirichletPolynomial archivedLatticeCoeff dottiePrefixEnd (dottieSharpCenter+d) -
      reading 11 12 archivedLatticeCoeff dottiePrefixEnd dottieSharpCenter d‖ < 751/10^15 := by
  have he := reading_error (by norm_num) (by norm_num : 0 < 12) archived_log archived_mass
    (archived_exp hd)
  refine he.trans_lt ?_
  calc
    _ ≤ (76000:ℝ) * (2054/1000 * (11*(67/2048))^12 /
        (2^(12-1:ℕ) * (12:ℕ).factorial)) := by gcongr
    _ < _ := by norm_num [Nat.factorial]

theorem archived_weight {d : ℂ} (hd : ‖d‖ ≤ 67/2048) {j : ℕ} (hj : j < 12) :
    ‖weight 11 12 d j‖ ≤ 8 := by
  let c := (j.factorial:ℂ) * (interpolant 11 12 (-d)).coeff j
  have he := interpolant_coeff_error (by norm_num) 12 (-d) (archived_exp hd) hj.le
  change ‖(-d)^j - c‖ ≤ _ at he
  rw [norm_neg] at he
  have h0 : 0 ≤ ‖d‖ := norm_nonneg _
  have hpow : ‖d‖^12 * (2*11:ℝ)^(12-j) ≤ ‖d‖^j := by
    have hb : (‖d‖*(2*11))^(12-j) ≤ 1 :=
      pow_le_one₀ (by positivity) (by linarith only [hd])
    have hh := mul_le_mul_of_nonneg_left hb (pow_nonneg h0 j)
    rw [mul_one, mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le] at hh
    exact hh
  have hc : ‖c‖ ≤ 4 * ‖d‖^j := by
    have ht := norm_sub_le ((-d)^j) ((-d)^j-c)
    rw [sub_sub_cancel, norm_pow, norm_neg] at ht
    rw [mul_right_comm] at he
    have he' := he.trans (mul_le_mul_of_nonneg_right hpow (by norm_num))
    linarith only [ht, he', pow_nonneg h0 j]
  change ‖(-32:ℂ)^j * c‖ ≤ 8
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_ofNat]
  calc
    _ ≤ (32:ℝ)^j * (4 * ‖d‖^j) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 4 * (32*‖d‖)^j := by rw [mul_pow]; ring
    _ ≤ 4 * (32*(67/2048):ℝ)^j := by gcongr
    _ ≤ 4 * (32*(67/2048):ℝ)^12 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj.le) (by norm_num)
    _ ≤ _ := by norm_num

theorem archived_normalized (j : ℕ) :
    ‖normalized archivedLatticeCoeff dottiePrefixEnd dottieSharpCenter j‖ ≤ 76000 := by
  rw [normalized, signedMoment, Finset.sum_div]
  refine (norm_sum_le _ _).trans (le_trans ?_ archived_mass)
  apply sum_le_sum
  intro n hn
  have ht := log_mem hn archived_log
  rw [norm_div, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat, Complex.ofReal_neg,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, Complex.norm_natCast]
  have hf : 1 ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hf)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.1 (by linarith only [ht.2] : Real.log (n+1) ≤ 32) _) (norm_nonneg _)

#print axioms reading_eq
#print axioms reading_error
#print axioms local_fourteen
#print axioms archived_twelve
#print axioms archived_weight
#print axioms archived_normalized

end
end QuarticModel.LiuMoments
