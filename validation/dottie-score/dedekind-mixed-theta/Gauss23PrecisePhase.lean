import Gauss23CoefficientTable
import GaussianFixedPointFast

/-! Enclose the oscillatory phase before rounding it to the Mellin interval scale. -/

namespace FieldTarget

open DottieOriented.NativeSpectrum.MellinFixed

private def phaseNumerator (m : ℕ) (j : Fin 16) (i : Fin 24) : GaussianInt :=
  ⟨0, (m : ℤ) * gauss23NodeNumerator j i⟩

private def phaseDenominator : ℕ := 8 * 10 ^ 30

private def phaseScale : ℕ := 2 ^ 192

private def phaseValue (m : ℕ) (j : Fin 16) (i : Fin 24) : GaussianInt :=
  gaussianFixedPointExpFast (phaseNumerator m j i) phaseDenominator phaseScale 9 40

def gauss23PrecisePhaseBox (m : ℕ) (j : Fin 16) (i : Fin 24) : ComplexBox :=
  let a := phaseValue m j i
  ⟨widen (fromRatio a.re phaseScale) 1, widen (fromRatio a.im phaseScale) 1⟩

private theorem phaseInput (m : ℕ) (j : Fin 16) (i : Fin 24) :
    gaussianScaled (phaseNumerator m j i) phaseDenominator =
      (((m : ℝ) * gauss23LogNode j i : ℝ) : ℂ) * Complex.I := by
  unfold phaseDenominator phaseNumerator gauss23LogNode gauss23NodeDenominator gauss24Denominator
    gaussianScaled
  simp only [GaussianInt.toComplex_def', Int.cast_mul, Int.cast_natCast, Int.cast_zero, zero_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  push_cast
  ring

set_option exponentiation.threshold 512 in
theorem gauss23_precisePhaseBox_contains {m : ℕ} (hm : m ≤ 64) (j : Fin 16) (i : Fin 24) :
    ComplexBox.Contains (gauss23PrecisePhaseBox m j i)
      (Complex.exp ((((m : ℝ) * gauss23LogNode j i : ℝ) : ℂ) * Complex.I)) := by
  have hDen : 0 < phaseDenominator := by norm_num [phaseDenominator]
  have hScale : 0 < phaseScale := by norm_num [phaseScale]
  have hR : (gaussianScaled (phaseNumerator m j i) phaseDenominator).re ≤ 0 := by
    rw [phaseInput]
    norm_num [Complex.mul_re]
  have hSmall : ‖gaussianScaled (phaseNumerator m j i) (phaseDenominator * 2 ^ 9)‖ ≤ 1 / 2 := by
    rw [show gaussianScaled (phaseNumerator m j i) (phaseDenominator * 2 ^ 9) =
        gaussianScaled (phaseNumerator m j i) phaseDenominator / (2 : ℂ) ^ 9 by
      simp only [gaussianScaled, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_div]]
    rw [phaseInput, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      norm_pow, Complex.norm_ofNat]
    have hM : (m : ℝ) ≤ 64 := by exact_mod_cast hm
    have ⟨hlo, hhi⟩ := gauss23_node_limits j i
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlo)]
    have h := mul_le_mul hM hhi hlo (by norm_num : (0 : ℝ) ≤ 64)
    norm_num at h ⊢
    linarith only [h]
  have h := norm_exp_sub_gaussianFixedPointExp (phaseNumerator m j i) hDen hScale 9 40 hR hSmall
    (by norm_num [phaseScale, Nat.factorial])
  rw [phaseInput, ← gaussianFixedPointExpFast_eq] at h
  have hErr : ‖Complex.exp ((((m : ℝ) * gauss23LogNode j i : ℝ) : ℂ) * Complex.I) -
      gaussianScaled (phaseValue m j i) phaseScale‖ ≤ 1 / (scale : ℝ) :=
    h.trans (by norm_num [phaseScale, scale, Nat.factorial])
  have hRead (a : GaussianInt) : gaussianScaled a phaseScale =
      (((a.re : ℝ) / (phaseScale : ℝ) : ℝ) : ℂ) +
        (((a.im : ℝ) / (phaseScale : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp only [gaussianScaled, GaussianInt.toComplex_def, Complex.ofReal_div,
      Complex.ofReal_intCast, Complex.ofReal_natCast]
    ring
  have hRe := (Complex.abs_re_le_norm _).trans hErr
  have hIm := (Complex.abs_im_le_norm _).trans hErr
  rw [hRead] at hRe hIm
  have hScale' : 0 < (phaseScale : ℤ) := by exact_mod_cast hScale
  constructor
  · apply widen_contains (ratio_contains (phaseValue m j i).re hScale')
    simpa only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, neg_zero, add_zero, Int.cast_natCast, Nat.cast_one] using hRe
  · apply widen_contains (ratio_contains (phaseValue m j i).im hScale')
    simpa only [Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_im, zero_add, Int.cast_natCast, Nat.cast_one] using hIm

def gauss23PreciseWeightBox (m : ℕ) (j : Fin 16) (i : Fin 24) : Box × Box :=
  let amplitude := mul (constant 2) (gauss23CachedAmplitudeBox j i)
  let phase := gauss23PrecisePhaseBox m j i
  (mul amplitude phase.re, mul amplitude phase.im)

theorem gauss23_preciseWeightBox_contains {m : ℕ} (hm : m ≤ 64) (j : Fin 16) (i : Fin 24) :
    Gauss23WeightContains (m : ℝ) (gauss23PreciseWeightBox m j i) j i := by
  have ha : Contains (gauss23CachedAmplitudeBox j i) (gauss23Amplitude j i) := by
    rw [gauss23_cachedAmplitudeBox_eq]
    exact gauss23_amplitudeBox_contains j i
  have hPhase := gauss23_precisePhaseBox_contains hm j i
  have hRe := hPhase.1
  have hIm := hPhase.2
  rw [Complex.exp_ofReal_mul_I_re] at hRe
  rw [Complex.exp_ofReal_mul_I_im] at hIm
  have hAmplitude := mul_contains (constant_contains 2) ha
  exact ⟨mul_contains hAmplitude hRe, mul_contains hAmplitude hIm⟩

theorem gauss23_preciseTableValue_contains {m : ℕ} (hm : m ≤ 64)
    (weights : Fin 16 → Fin 24 → Box × Box) (values : ℕ → ComplexBox)
    (hWeights : ∀ j i, weights j i = gauss23PreciseWeightBox m j i)
    (hValues : ∀ k : Fin 37, values k.val = gauss23SharedValueCoefficient weights k.val)
    (k : ℕ) (hk : k ≤ 36) :
    ComplexBox.Contains (values k) (gauss23CenteredCoeff false (m : ℝ) k) := by
  rw [hValues ⟨k, by omega⟩]
  apply gauss23_sharedValueCoefficient_contains weights (m : ℝ)
  intro j i
  rw [hWeights j i]
  exact gauss23_preciseWeightBox_contains hm j i

#print axioms gauss23_precisePhaseBox_contains
#print axioms gauss23_preciseTableValue_contains

end FieldTarget
