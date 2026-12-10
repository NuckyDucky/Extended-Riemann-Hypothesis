import CylinderHeatLandau
import Discriminant23ClassLogDerivative

/-! Specialize the independently replayed heat receiver to the actual
discriminant -23 class logarithmic derivative. No prime power is removed. -/

namespace FieldTarget

open Complex IsDedekindDomain NumberField
open scoped NumberField

noncomputable section

def fullHeatCoeff (n : ℕ) : ℝ :=
  (discriminant23FullLogDerivCoeff n).re

theorem fullHeatCoeff_complex (n : ℕ) :
    (fullHeatCoeff n : ℂ) = discriminant23FullLogDerivCoeff n := by
  apply Complex.ext
  · simp [fullHeatCoeff]
  · have hram : (discriminant23RamifiedLogDerivCoeff n).im = 0 := by
      unfold discriminant23RamifiedLogDerivCoeff
      split_ifs
      · rw [Complex.neg_im, Complex.ofReal_im, neg_zero]
      · exact Complex.zero_im
    rw [Complex.ofReal_im, discriminant23FullLogDerivCoeff, Complex.add_im,
      discriminant23_unramifiedLogDerivCoeff_im, hram, add_zero]

theorem fullHeatCoeff_bound (n : ℕ) :
    ‖(fullHeatCoeff n : ℂ)‖ ≤ 2 * (n : ℝ) := by
  rw [fullHeatCoeff_complex]
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hn
    have hPow : IsPrimePow (p ^ k) := (isPrimePow_nat_iff _).mpr ⟨p, k, hp, hk, rfl⟩
    have hpn : (p : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (pow_pos hp.pos k) (dvd_pow_self p hk.ne')
    have hlogle : Real.log (p : ℝ) ≤ ((p ^ k : ℕ) : ℝ) :=
      (Real.log_le_self (Nat.cast_nonneg p)).trans hpn
    by_cases h23 : p = 23
    · subst p
      have hMin : (23 ^ k : ℕ).minFac = 23 := hp.pow_minFac hk.ne'
      have hz : discriminant23UnramifiedLogDerivCoeff (23 ^ k) = 0 := by
        simp [discriminant23UnramifiedLogDerivCoeff, hPow, hMin]
      have hr : discriminant23RamifiedLogDerivCoeff (23 ^ k) = -(Real.log 23 : ℂ) := by
        simp [discriminant23RamifiedLogDerivCoeff, hPow, hMin]
      rw [discriminant23FullLogDerivCoeff, hz, hr, zero_add, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]
      have hl : Real.log (23 : ℝ) ≤ ((23 ^ k : ℕ) : ℝ) := by
        simpa only [Nat.cast_ofNat] using hlogle
      exact hl.trans (by linarith [show (0 : ℝ) ≤ ((23 ^ k : ℕ) : ℝ) by positivity])
    · have hMin : (p ^ k).minFac ≠ 23 := (hp.pow_minFac hk.ne').trans_ne h23
      have hr : discriminant23RamifiedLogDerivCoeff (p ^ k) = 0 := by
        simp [discriminant23RamifiedLogDerivCoeff, hMin]
      rw [discriminant23FullLogDerivCoeff, hr, add_zero]
      exact (discriminant23_unramifiedLogDerivCoeff_bound p hp k hk).trans
        (mul_le_mul_of_nonneg_left hlogle (by norm_num))
  · rw [discriminant23_fullLogDerivCoeff_of_not_primePower hn, norm_zero]
    positivity

theorem fullHeatCoeff_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (fullHeatCoeff n : ℂ)) s
      (logDeriv discriminant23ClassFactor s) := by
  simpa only [fullHeatCoeff_complex] using discriminant23_classFactor_rationalLogDeriv_hasSum hs

theorem fullHeatCoeff_trace
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 (discriminant23QuadraticSubfield : Type)))
    (P : HeightOneSpectrum (𝓞 Discriminant23GaloisField))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (σ : Gal(Discriminant23GaloisField/ℚ))
    (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) (k : ℕ) (hk : 0 < k) :
    fullHeatCoeff (p.asIdeal.absNorm ^ k) =
      -Real.log p.asIdeal.absNorm * (discriminant23StandardTrace (σ ^ k) : ℝ) := by
  unfold fullHeatCoeff
  rw [discriminant23_fullLogDerivCoeff_primePower p k hk,
    discriminant23_rationalEulerLogCoeff_eq_trace p hp q P hq hP σ hσ k]
  rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero,
    Complex.intCast_re]

theorem fullHeatCoeff_trace_period
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 (discriminant23QuadraticSubfield : Type)))
    (P : HeightOneSpectrum (𝓞 Discriminant23GaloisField))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (σ : Gal(Discriminant23GaloisField/ℚ))
    (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) (k : ℕ) (hk : 0 < k) :
    fullHeatCoeff (p.asIdeal.absNorm ^ (k + orderOf σ)) =
      fullHeatCoeff (p.asIdeal.absNorm ^ k) := by
  rw [fullHeatCoeff_trace p hp q P hq hP σ hσ _ (by omega),
    fullHeatCoeff_trace p hp q P hq hP σ hσ k hk,
    pow_add, pow_orderOf_eq_one, mul_one]

theorem fullHeatCoeff_ramified
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm = 23)
    (k : ℕ) (hk : 0 < k) :
    fullHeatCoeff (p.asIdeal.absNorm ^ k) = -Real.log 23 := by
  unfold fullHeatCoeff
  rw [discriminant23_fullLogDerivCoeff_primePower p k hk,
    discriminant23_rationalEulerLogCoeff_at_twenty_three p hp k, mul_one, hp,
    Complex.neg_re, Complex.ofReal_re]
  norm_num

theorem fullHeat_poleData :
    Deduction.PoleData (CylinderSmoothing.logHeat fullHeatCoeff)
      (fun z => CylinderHeatLandau.heatTransform fullHeatCoeff discriminant23ClassFactor
        (fun _ => 0) (z + ((1 / 2 : ℝ) : ℂ)))
      (DyadicPrimeWindow.shiftedZeros discriminant23ClassFactor (1 / 2)) := by
  apply CylinderHeatLandau.heat_poleData_of_hasSum (B := 2)
  · norm_num
  · exact fullHeatCoeff_bound
  · exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      discriminant23_classFactor_entire).mono (Set.subset_univ _)
  · exact fun _ _ => analyticAt_const
  · refine ⟨2, by norm_num, ?_⟩
    exact (discriminant23_classFactor_ne_zero_and_logDeriv_hasSum
      (Or.inl rfl : 1 = 1 ∨ 1 = 2) (by norm_num)).1
  · intro s hs
    simpa only [sub_zero] using fullHeatCoeff_hasSum hs

/-- The remaining arithmetic hypothesis concerns the complete heat series.
No finite numerical experiment supplies this hypothesis. -/
theorem classFold_ne_zero_of_fullHeatArea
    (hArea : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ,
      ∃ U ≥ U₀, DyadicPrimeWindow.windowPositiveArea
        (CylinderSmoothing.logHeat fullHeatCoeff) 0 δ U ≤ Real.exp (κ*U))
    {w : ℂ} (hlo : 1/2 < w.re) (hhi : w.re < 1) :
    discriminant23CharacterFold w ≠ 0 := by
  have hH : AnalyticOnNhd ℂ discriminant23ClassFactor {s : ℂ | (1/2:ℝ) < s.re} :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      discriminant23_classFactor_entire).mono (Set.subset_univ _)
  have hne : ∃ s : ℂ, (1/2:ℝ) < s.re ∧ discriminant23ClassFactor s ≠ 0 := by
    refine ⟨2, by norm_num, ?_⟩
    exact (discriminant23_classFactor_ne_zero_and_logDeriv_hasSum
      (Or.inl rfl : 1 = 1 ∨ 1 = 2) (by norm_num)).1
  have h := CylinderHeatLandau.nonzero_right_of_cofinal_heat_area
    (b := fullHeatCoeff) (H := discriminant23ClassFactor) (Q := fun _ => 0)
    (B := 2) (by norm_num) fullHeatCoeff_bound hH
    (fun _ _ => analyticAt_const) hne
    (fun _ hs => by simpa only [sub_zero] using fullHeatCoeff_hasSum hs)
    hArea hlo hhi
  exact fun hz => h ((discriminant23_classFactor_zero_iff_fold (by linarith)).mpr hz)

end
end FieldTarget

#print axioms FieldTarget.fullHeatCoeff_complex
#print axioms FieldTarget.fullHeatCoeff_bound
#print axioms FieldTarget.fullHeatCoeff_hasSum
#print axioms FieldTarget.fullHeatCoeff_trace
#print axioms FieldTarget.fullHeatCoeff_trace_period
#print axioms FieldTarget.fullHeatCoeff_ramified
#print axioms FieldTarget.fullHeat_poleData
#print axioms FieldTarget.classFold_ne_zero_of_fullHeatArea
