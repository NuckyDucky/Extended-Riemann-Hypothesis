import LiuStepFive
import TwoCutoffRamp
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic

namespace LiuTauCetiCeiling

open Finset FieldTarget FieldTarget.LiuStepFive RampPrimeWindow
open scoped NumberField ArithmeticFunction.vonMangoldt

noncomputable section

/-- Liu's cell bound, read contrapositively in the descending direction. -/
theorem crossing_forces_suffix_deficit
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (m : ℕ) (E : ℝ)
    (crossing : E * Real.log m < centeredSplitPrimeCellScore L m - centeredSplitPrimeCellScore K m) :
    ∃ k < m, E < (Module.finrank ℚ K : ℝ) * splitCellSuffixCount K m k -
      (Module.finrank ℚ L : ℝ) * splitCellSuffixCount L m k := by
  by_contra! h
  exact (not_le_of_gt crossing) (relative_cell_le_of_suffix_counts K L m E h)

/-- Supply the native Tau Ceti Riesz sum with the signed rational
coefficients used in the ERH cutoff. -/
def tauReading (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  (TauCeti.rieszSum (fun n => ((Λ n * f n : ℝ) : ℂ)) x).re

theorem tauReading_eq_ramp (f : ℕ → ℝ) (x : ℝ) :
    tauReading f x = centeredRamp f 0 x := by
  unfold tauReading
  rw [TauCeti.rieszSum_eq_sum_max_of_floor_le _ (le_refl ⌊x⌋₊),
    centeredRamp_eq_sum]
  simp only [zero_mul, sub_zero, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  apply sum_subset
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  · intro n hr hi
    have hzero : n = 0 := by
      have hn := Nat.le_of_lt_succ (mem_range.mp hr)
      by_contra h
      exact hi (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h, hn⟩)
    subst n
    simp

theorem tauTwoCut_eq (f : ℕ → ℝ) (x : ℝ) :
    (1 / 2) * tauReading f (2*x) - tauReading f x = twoCutoffRamp f x := by
  rw [tauReading_eq_ramp, tauReading_eq_ramp, twoCutoffRamp]

/-- An excessive Tau Ceti two-cutoff reading forces an excessive weighted prefix. -/
theorem tauTwoCut_crossing_forces_prefix (f : ℕ → ℝ) {x H : ℝ} (hx : 1 ≤ x)
    (high : H < (1 / 2) * tauReading f (2*x) - tauReading f x) :
    ∃ n : ℕ, ⌊x⌋₊ ≤ n ∧ n ≤ ⌊2*x⌋₊ ∧ 2*H < ∑ k ∈ range (n+1), Λ k * f k := by
  rw [tauTwoCut_eq] at high
  by_contra! h
  have hb := twoCutoffRamp_le_of_window_prefix_bound f hx h
  linarith

end
end LiuTauCetiCeiling

#print axioms LiuTauCetiCeiling.crossing_forces_suffix_deficit
#print axioms LiuTauCetiCeiling.tauReading_eq_ramp
#print axioms LiuTauCetiCeiling.tauTwoCut_eq
#print axioms LiuTauCetiCeiling.tauTwoCut_crossing_forces_prefix
