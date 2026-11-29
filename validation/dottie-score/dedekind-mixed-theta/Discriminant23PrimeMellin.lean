import Discriminant23ClassLogDerivative
import DyadicPoleData

/-! The pole data of the actual class factor from its unramified rational
prime coefficients. The prime at 23 and the higher prime powers contribute
holomorphic corrections on the right half of the critical strip. -/

namespace FieldTarget

noncomputable section

/-- Signed coefficients on rational primes other than 23. -/
def discriminant23PrimeLogWeight (n : ℕ) : ℝ :=
  (RationalPrimePowers.primeCoefficients discriminant23UnramifiedLogDerivCoeff n).re

/-- The parts subtracted from the logarithmic derivative to obtain the
unramified prime-only series. -/
def discriminant23PrimeLogCorrection (s : ℂ) : ℂ :=
  discriminant23RamifiedLogDeriv s +
    RationalPrimePowers.correction discriminant23UnramifiedLogDerivCoeff s

theorem discriminant23_primeLogCorrection_analytic :
    AnalyticOnNhd ℂ discriminant23PrimeLogCorrection {s : ℂ | 1 / 2 < s.re} :=
  (discriminant23_ramifiedLogDeriv_analytic.mono
    (fun _ h => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans_lt h)).add
    discriminant23_unramifiedPrimePowerCorrection_analytic

theorem discriminant23_classFactor_primeLogDeriv_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (discriminant23PrimeLogWeight n : ℂ)) s
      (logDeriv discriminant23ClassFactor s - discriminant23PrimeLogCorrection s) := by
  have h := discriminant23_unramifiedPrime_hasSum_sub_corrections
    ((by norm_num : (1 / 2 : ℝ) < 1).trans hs)
    (discriminant23_classFactor_rationalLogDeriv_hasSum hs)
  have hCoefficient : (fun n => (discriminant23PrimeLogWeight n : ℂ)) =
      RationalPrimePowers.primeCoefficients discriminant23UnramifiedLogDerivCoeff := by
    funext n
    apply Complex.ext
    · rfl
    · exact (discriminant23_unramifiedPrimeCoefficients_im n).symm
  rw [hCoefficient]
  convert h using 1
  unfold discriminant23PrimeLogCorrection
  ring

theorem discriminant23_classFactor_primeWindow_poleData :
    Deduction.PoleData (DyadicPrimeWindow.logWindow discriminant23PrimeLogWeight (1 / 2))
      (fun z => DyadicPrimeWindow.correctedTransform discriminant23ClassFactor
        discriminant23PrimeLogCorrection (z + ((1 / 2 : ℝ) : ℂ)))
      (DyadicPrimeWindow.shiftedZeros discriminant23ClassFactor (1 / 2)) := by
  apply DyadicPrimeWindow.poleData_of_hasSum (by norm_num)
  · exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      discriminant23_classFactor_entire).mono (Set.subset_univ _)
  · exact discriminant23_primeLogCorrection_analytic
  · refine ⟨2, by norm_num, ?_⟩
    exact (discriminant23_classFactor_ne_zero_and_logDeriv_hasSum
      (Or.inl rfl : 1 = 1 ∨ 1 = 2) (by norm_num)).1
  · exact fun _ => discriminant23_classFactor_primeLogDeriv_hasSum

#print axioms discriminant23_primeLogCorrection_analytic
#print axioms discriminant23_classFactor_primeLogDeriv_hasSum
#print axioms discriminant23_classFactor_primeWindow_poleData

end
end FieldTarget
