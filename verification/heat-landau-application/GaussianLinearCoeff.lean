import Lib.Analytic.DirichletTheta.MellinTheta

namespace ERH.ExternalResearch

open Complex MeasureTheory

noncomputable section

/-- Normalize linearly growing coefficients to the compact bounded-coefficient
Gaussian theorem. The zero coefficient is automatically mapped to zero. -/
def normalizedGaussianCoeff (B : ℝ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  b n / ((B * (n : ℝ) : ℝ) : ℂ)

theorem normalizedGaussianCoeff_norm_le (B : ℝ) (hB : 0 < B) (b : ℕ → ℂ)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ)) (n : ℕ) :
    ‖normalizedGaussianCoeff B b n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [normalizedGaussianCoeff, hn]
  · have hnp : 0 < n := Nat.pos_of_ne_zero hn
    rw [normalizedGaussianCoeff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by positivity : 0 < B * (n : ℝ))).mpr (hb n)

/-- Exact Mellin transform of the normalized Gaussian reading; this does
not by itself assert a meromorphic continuation for the unnormalized reading. -/
theorem normalizedGaussian_mellin (B : ℝ) (hB : 0 < B) (b : ℕ → ℂ)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ)) (j : Fin 2) {s : ℂ} (hs : 1 < s.re) :
    mellin (gaussianTheta j (normalizedGaussianCoeff B b)) s =
      gaussianMellin j s * LSeries (normalizedGaussianCoeff B b) s :=
  mellin_gaussianTheta (normalizedGaussianCoeff_norm_le B hB b hb) hs

/-- At a positive integer index, multiplying the odd Gaussian by the
normalized coefficient cancels its index factor. -/
theorem normalizedGaussian_atom (B : ℝ) (hB : 0 < B) (b : ℕ → ℂ)
    (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    normalizedGaussianCoeff B b n *
      (gaussianMonomial (1 : Fin 2) ((n : ℝ) * t) : ℂ) =
    ((t / B : ℝ) : ℂ) *
      (b n * (gaussianMonomial (0 : Fin 2) ((n : ℝ) * t) : ℂ)) := by
  have hbc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp [normalizedGaussianCoeff, gaussianMonomial, Complex.ofReal_mul,
    Complex.ofReal_div]
  field_simp [hbc, hnc] <;> ring

end
end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.normalizedGaussianCoeff_norm_le
#print axioms ERH.ExternalResearch.normalizedGaussian_mellin
#print axioms ERH.ExternalResearch.normalizedGaussian_atom
