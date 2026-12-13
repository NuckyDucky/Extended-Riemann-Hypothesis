import GaussianLinearCoeff

/-! Recover the unnormalized even Gaussian from the bounded odd reading,
including the spectral shift in the actual L-series. -/
namespace ERH.ExternalResearch

open Complex MeasureTheory
open scoped BigOperators

noncomputable section

def rawGaussian (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ+, b n * (gaussianMonomial (0 : Fin 2) ((n : ℝ) * t) : ℂ)

theorem normalizedGaussian_term_shift (B : ℝ) (hB : 0 < B)
    (b : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (normalizedGaussianCoeff B b) (s - 1) n =
      LSeries.term b s n / (B : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hbc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
    have hpow : (n : ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnc)
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [normalizedGaussianCoeff, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.cpow_sub _ _ hnc, Complex.cpow_one]
    field_simp [hnc,hbc,hpow]

theorem normalizedGaussian_lseries_shift (B : ℝ) (hB : 0 < B)
    (b : ℕ → ℂ) (s : ℂ) :
    LSeries (normalizedGaussianCoeff B b) (s - 1) =
      LSeries b s / (B : ℂ) := by
  simp only [LSeries, normalizedGaussian_term_shift B hB b s, tsum_div_const]

theorem normalizedOdd_eq_rawGaussian (B : ℝ) (hB : 0 < B)
    (b : ℕ → ℂ) (t : ℝ) :
    gaussianTheta (1 : Fin 2) (normalizedGaussianCoeff B b) t =
      ((t/B : ℝ) : ℂ) * rawGaussian b t := by
  unfold gaussianTheta rawGaussian
  rw [← tsum_mul_left]
  exact tsum_congr fun n => normalizedGaussian_atom B hB b n
    (Nat.ne_of_gt n.pos) t

theorem rawGaussian_scaled (B : ℝ) (hB : 0 < B)
    (b : ℕ → ℂ) (t : ℝ) :
    (t : ℂ) * rawGaussian b t =
      (B : ℂ) * gaussianTheta (1 : Fin 2) (normalizedGaussianCoeff B b) t := by
  rw [normalizedOdd_eq_rawGaussian B hB b t, Complex.ofReal_div]
  have hbc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  field_simp [hbc]

theorem gaussianMultiplier_eq {s : ℂ} (hs : 0 < s.re) :
    gaussianMellin (0 : Fin 2) s = Complex.Gammaℝ s / 2 := by
  simpa using (gaussianMellin_eq (j := (0 : Fin 2)) hs)

theorem rawGaussian_mellin (B : ℝ) (hB : 0 < B) (b : ℕ → ℂ)
    (hb : ∀ n, ‖b n‖ ≤ B*(n : ℝ)) {s : ℂ} (hs : 2 < s.re) :
    mellin (rawGaussian b) s = gaussianMellin (0 : Fin 2) s * LSeries b s := by
  have hs' : 1 < (s-1).re := by simp only [Complex.sub_re,Complex.one_re]; linarith
  have hg : gaussianMellin (1 : Fin 2) (s-1) = gaussianMellin (0 : Fin 2) s := by
    rw [gaussianMellin_eq (j := (1 : Fin 2)) (zero_lt_one.trans hs'),
      gaussianMultiplier_eq (by linarith : 0 < s.re)]
    norm_num
  have hscale : (fun t : ℝ => (t : ℂ)^(1:ℂ) • rawGaussian b t) =
      (fun t : ℝ => (B : ℂ) • gaussianTheta (1 : Fin 2) (normalizedGaussianCoeff B b) t) := by
    funext t
    simpa only [Complex.cpow_one,smul_eq_mul] using rawGaussian_scaled B hB b t
  have he := mellin_cpow_smul (rawGaussian b) (s-1) (1:ℂ)
  rw [hscale,sub_add_cancel,mellin_const_smul] at he
  rw [← he,smul_eq_mul,normalizedGaussian_mellin B hB b hb (1:Fin 2) hs',
    normalizedGaussian_lseries_shift B hB b s,hg]
  have hbc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  field_simp [hbc]

theorem rawGaussian_bound (B : ℝ) (hB : 0 < B) (b : ℕ → ℂ)
    (hb : ∀ n, ‖b n‖ ≤ B*(n : ℝ)) {t : ℝ} (ht : 0 < t) :
    ‖rawGaussian b t‖ ≤ 3*B*Real.exp (-t)/t^2 := by
  have h := (summable_and_norm_gaussianTheta_le (j := (1:Fin 2))
    (normalizedGaussianCoeff_norm_le B hB b hb) ht).2
  rw [normalizedOdd_eq_rawGaussian B hB b t,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg ht.le hB.le)] at h
  calc
    _ ≤ (3*Real.exp (-t)/t)/(t/B) :=
      (le_div_iff₀ (div_pos ht hB)).mpr (by simpa only [mul_comm] using h)
    _ = _ := by field_simp [ht.ne',hB.ne']

theorem rawGaussian_measurable (b : ℕ → ℂ) : Measurable (rawGaussian b) := by
  unfold rawGaussian
  apply Measurable.tsum
  intro n
  unfold gaussianMonomial
  fun_prop

theorem rawGaussian_real (b : ℕ → ℝ) (t : ℝ) :
    ((rawGaussian (fun n => (b n:ℂ)) t).re:ℂ) =
      rawGaussian (fun n => (b n:ℂ)) t := by
  have he : rawGaussian (fun n => (b n:ℂ)) t =
      ((∑' n : ℕ+, b n * gaussianMonomial (0:Fin 2) ((n:ℝ)*t) : ℝ):ℂ) := by
    simp only [rawGaussian,Complex.ofReal_tsum,Complex.ofReal_mul]
  rw [he,Complex.ofReal_re]

end
end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.normalizedGaussian_term_shift
#print axioms ERH.ExternalResearch.normalizedGaussian_lseries_shift
#print axioms ERH.ExternalResearch.normalizedOdd_eq_rawGaussian
#print axioms ERH.ExternalResearch.rawGaussian_scaled
#print axioms ERH.ExternalResearch.gaussianMultiplier_eq
#print axioms ERH.ExternalResearch.rawGaussian_mellin
#print axioms ERH.ExternalResearch.rawGaussian_bound
#print axioms ERH.ExternalResearch.rawGaussian_measurable
#print axioms ERH.ExternalResearch.rawGaussian_real
