import DedekindRelativePrimeArea

/-! Arithmetic proof bodies from DedekindRelativePrimePrefix.lean, Git blob
6636ee30d14023d9478b64eeeea53c7dab3189f2. The two private lemmas and public estimate below
are verbatim. Their original module also imports the two-cutoff zero-exclusion
receiver. Here the estimate needs only the relative prime coefficients and
higher-prime-power summability. -/

namespace FieldTarget.HistoricalRelativePrimeError
open ArtinPrimitiveRootsConjecture Finset NumberField Set
open scoped Classical
open private relativeCoeff relativeCoeff_le relativePrimeScore_cast from DedekindRelativePrimeArea

noncomputable section
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

private theorem relativePrefix_error_term (θ : ℝ) (k : ℕ) :
    |numberFieldMangoldt K k - numberFieldMangoldt L k - relativeDedekindPrimeScore K L k| =
      ‖LSeries.term (RationalPrimePowers.higherCoefficients (relativeCoeff K L)) (θ : ℂ) k‖ *
        (k : ℝ) ^ θ := by
  have hPrime := congrFun (relativePrimeScore_cast K L) k
  by_cases hp : k.Prime
  · simp [RationalPrimePowers.primeCoefficients, hp, relativeCoeff, ← Complex.ofReal_sub] at hPrime
    simp [hPrime, LSeries.norm_term_eq, RationalPrimePowers.higherCoefficients,
      RationalPrimePowers.higherSupport, hp]
  · have hScore : relativeDedekindPrimeScore K L k = 0 := by
      simpa [RationalPrimePowers.primeCoefficients, hp] using hPrime
    by_cases hk : IsPrimePow k
    · rw [hScore, sub_zero, LSeries.norm_term_eq]
      simp only [hk.ne_zero, ite_false, Complex.ofReal_re, RationalPrimePowers.higherCoefficients,
        RationalPrimePowers.higherSupport, mem_ofPred_eq, hk, hp, not_false_eq_true, and_self,
        indicator_of_mem, relativeCoeff, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk.pos) _).ne').symm
    · simp [hScore, numberFieldMangoldt_off_primePowers K hk,
        numberFieldMangoldt_off_primePowers L hk, LSeries.norm_term_eq,
        RationalPrimePowers.higherCoefficients, RationalPrimePowers.higherSupport, hk]

/-- The absolute contribution from higher prime powers in the prefix. -/
private theorem relativeDedekindPrimePrefix_abs_error_sum {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ D ≥ 0, ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ range (n + 1),
        |numberFieldMangoldt K k - numberFieldMangoldt L k - relativeDedekindPrimeScore K L k|) ≤
        D * Real.exp (θ * Real.log n) := by
  let g (k : ℕ) :=
    ‖LSeries.term (RationalPrimePowers.higherCoefficients (relativeCoeff K L)) (θ : ℂ) k‖
  have hg : Summable g := RationalPrimePowers.correction_summable_norm
    (C := (Module.finrank ℚ K : ℝ) + Module.finrank ℚ L) (by positivity)
    (relativeCoeff_le K L) (by simpa only [Complex.ofReal_re] using hθ)
  let D := ∑' k : ℕ, g k
  refine ⟨D, tsum_nonneg (fun k ↦ norm_nonneg _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.succ_le_iff.mp hn
  rw [mul_comm θ (Real.log n), ← Real.rpow_def_of_pos hn_pos]
  calc
    _ = ∑ k ∈ range (n + 1), g k * (k : ℝ) ^ θ :=
      sum_congr rfl (fun k _ ↦ relativePrefix_error_term K L θ k)
    _ ≤ ∑ k ∈ range (n + 1), g k * (n : ℝ) ^ θ := by
      apply sum_le_sum
      intro k hk
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg k) hkn (by linarith)) (norm_nonneg _)
    _ ≤ D * (n : ℝ) ^ θ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hg.sum_le_tsum _ (fun k _ ↦ norm_nonneg _)) (by positivity)

/-- The full prefix and the prime-only prefix differ by at most a constant
times `n ^ θ` for all `θ > 1/2`, without a zero-location hypothesis. -/
theorem relativeDedekindPrimePrefix_error {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ D ≥ 0, ∀ n : ℕ, 1 ≤ n →
      |(∑ k ∈ range (n + 1), (numberFieldMangoldt K k - numberFieldMangoldt L k)) -
        (∑ k ∈ range (n + 1), relativeDedekindPrimeScore K L k)| ≤ D * Real.exp (θ * Real.log n) := by
  obtain ⟨D, hD, h⟩ := relativeDedekindPrimePrefix_abs_error_sum K L hθ
  refine ⟨D, hD, fun n hn ↦ ?_⟩
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (h n hn)

end
end FieldTarget.HistoricalRelativePrimeError

#print axioms FieldTarget.HistoricalRelativePrimeError.relativeDedekindPrimePrefix_error
