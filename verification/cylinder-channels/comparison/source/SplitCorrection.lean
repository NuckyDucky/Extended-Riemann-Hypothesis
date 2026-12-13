import DedekindGaloisSplitCells
import RationalPrimePowers

namespace CylinderBand.Mellin
open FieldTarget Complex NumberField Filter LSeries
open scoped Classical
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def splitPrimeCoefficients : ArithmeticFunction ℂ :=
  ⟨fun n => if n.Prime ∧ rationalPrimeSplitsCompletely K n then
      (Module.finrank ℚ K : ℂ) * (Real.log n : ℂ) else 0, by simp⟩

theorem splitPrimeCoefficients_apply (n : ℕ) :
    splitPrimeCoefficients K n = if n.Prime ∧ rationalPrimeSplitsCompletely K n then
      (Module.finrank ℚ K : ℂ) * (Real.log n : ℂ) else 0 := rfl

def splitRemainder : ℕ → ℂ :=
  (fun n => (numberFieldMangoldt K n : ℂ)) - ⇑(splitPrimeCoefficients K)

def splitCorrection : ℂ → ℂ := LSeries (splitRemainder K)

variable [IsGalois ℚ K]

theorem splitRemainder_eventually :
    splitRemainder K =ᶠ[atTop] RationalPrimePowers.higherCoefficients
      (fun n => (numberFieldMangoldt K n : ℂ)) := by
  filter_upwards [eventually_gt_atTop (discr K).natAbs] with p hpLarge
  rw [splitRemainder, Pi.sub_apply, splitPrimeCoefficients_apply]
  by_cases hp : p.Prime
  · have hdisc : ¬ (p : ℤ) ∣ discr K := by
      intro hd
      have hdNat : p ∣ (discr K).natAbs := by
        simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
      have hpos : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
      exact hpLarge.not_ge (Nat.le_of_dvd hpos hdNat)
    have hm := numberFieldMangoldt_primePower K hp (k := 1) (by decide)
    rw [pow_one, residueDegreeMass_one_eq_splitDegree K hp hdisc] at hm
    by_cases h : rationalPrimeSplitsCompletely K p <;>
      simp [RationalPrimePowers.higherCoefficients, RationalPrimePowers.higherSupport, hp, hm, h]
  · by_cases h : IsPrimePow p
    · simp [RationalPrimePowers.higherCoefficients, RationalPrimePowers.higherSupport, hp, h]
    · simp [RationalPrimePowers.higherCoefficients, RationalPrimePowers.higherSupport, hp, h,
        numberFieldMangoldt_off_primePowers K h]

theorem splitCorrection_summable_norm {z : ℂ} (hz : 1/2 < z.re) :
    Summable (fun n => ‖LSeries.term (splitRemainder K) z n‖) := by
  have hb : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 2 ≤ k →
      ‖(numberFieldMangoldt K (p ^ k) : ℂ)‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log p := by
    intro p hp k hk
    rw [Complex.norm_real, Real.norm_eq_abs, numberFieldMangoldt_primePower K hp (by omega)]
    have hl := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1:ℝ) ≤ p)
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast residueDegreeMass_le_finrank K hp k) hl
  apply (RationalPrimePowers.correction_summable_norm
    (b := fun n => (numberFieldMangoldt K n : ℂ)) (by positivity) hb hz).congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [splitRemainder_eventually K] with n hn
  simp only [LSeries.term_def, hn]

theorem splitCorrection_analytic :
    AnalyticOnNhd ℂ (splitCorrection K) {z : ℂ | 1 / 2 < z.re} := by
  have ha : abscissaOfAbsConv (splitRemainder K) ≤ ((1 / 2 : ℝ) : EReal) :=
    abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs ↦
      (splitCorrection_summable_norm K (by simpa only [Complex.ofReal_re] using hs)).of_norm
  exact (LSeries_analyticOnNhd (splitRemainder K)).mono fun s hs ↦
    ha.trans_lt (by exact_mod_cast (show (1 / 2 : ℝ) < s.re from hs))

theorem splitPrime_hasSum {z : ℂ} (hz : 1 < z.re) :
    LSeriesHasSum (splitPrimeCoefficients K) z
      (-logDeriv (NumberField.dedekindZeta K) z - splitCorrection K z) := by
  have h : LSeriesSummable (splitRemainder K) z :=
    (splitCorrection_summable_norm K (by linarith)).of_norm
  simpa only [splitCorrection, splitRemainder, sub_sub_cancel] using
    (numberFieldMangoldt_hasSum K hz).sub h.LSeriesHasSum

theorem splitCorrection_bound {a : ℝ} (ha : 1/2 < a) :
    ∃ B ≥ 0, ∀ z : ℂ, a ≤ z.re → ‖splitCorrection K z‖ ≤ B := by
  let b := splitRemainder K
  have hSum {z : ℂ} (hz : 1/2 < z.re) : Summable (fun n => ‖LSeries.term b z n‖) :=
    splitCorrection_summable_norm K hz
  have haSum := hSum (z := (a : ℂ)) (by simpa only [ofReal_re] using ha)
  refine ⟨∑' n, ‖LSeries.term b (a : ℂ) n‖, tsum_nonneg fun n => norm_nonneg _, fun z hz => ?_⟩
  have hzSum := hSum (ha.trans_le hz)
  change ‖∑' n, LSeries.term b z n‖ ≤ _
  refine (norm_tsum_le_tsum_norm hzSum).trans (hzSum.tsum_le_tsum ?_ haSum)
  intro n
  by_cases hn : n = 0
  · simp only [hn, LSeries.term_zero, norm_zero, le_refl]
  simp only [LSeries.norm_term_eq, ite_eq_right hn, ofReal_re]
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact div_le_div_of_nonneg_left (norm_nonneg _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn₁) _) (Real.rpow_le_rpow_of_exponent_le hn₁ hz)

#print axioms CylinderBand.Mellin.splitPrimeCoefficients_apply
#print axioms CylinderBand.Mellin.splitRemainder_eventually
#print axioms CylinderBand.Mellin.splitCorrection_summable_norm
#print axioms CylinderBand.Mellin.splitCorrection_analytic
#print axioms CylinderBand.Mellin.splitPrime_hasSum
#print axioms CylinderBand.Mellin.splitCorrection_bound

end
end CylinderBand.Mellin
