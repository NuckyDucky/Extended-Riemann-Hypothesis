import DedekindDiscriminant23Height100KernelCertificate
import DedekindGaloisDottieTarget

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex
open scoped ComplexConjugate

private theorem height100_distance_of_right_half {w : ℂ}
    (hRe : 1 / 2 ≤ w.re) (hOne : w.re ≤ 1) (hHeight : (w.im - 100) ^ 2 ≤ 5 / 64) :
    ‖w - discriminant23Height100Center‖ ≤ 3 / 8 := by
  have hReal : |w.re - 3 / 4| ≤ 1 / 4 := abs_le.mpr
    ⟨by linarith only [hRe], by linarith only [hOne]⟩
  have hRealSq : (w.re - 3 / 4) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs (w.re - 3 / 4)]
    exact pow_le_pow_left₀ (abs_nonneg _) hReal 2
  have hSquare : ‖w - discriminant23Height100Center‖ ^ 2 =
      (w.re - 3 / 4) ^ 2 + (w.im - 100) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [discriminant23Height100Center, Complex.sub_re, Complex.sub_im, pow_two]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  linarith only [hSquare, hRealSq, hHeight]

private theorem height100_galois_of_positive_band {w : ℂ}
    (hlo : 0 < w.re) (hhi : w.re < 1) (hHeight : (w.im - 100) ^ 2 ≤ 5 / 64) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 := by
  have hRight (v : ℂ) (hRe : 1 / 2 ≤ v.re) (hHi : v.re < 1)
      (hT : (v.im - 100) ^ 2 ≤ 5 / 64) : mixedThetaContinuation Discriminant23GaloisField v ≠ 0 :=
    (discriminant23_height100_ne_zero_of_exact_coefficients_within_strip
      height100_taylor_coefficients_enclosed (by linarith only [hRe]) hHi
      (height100_distance_of_right_half hRe hHi.le hT)).1
  by_cases hRe : 1 / 2 ≤ w.re
  · exact hRight w hRe hhi hHeight
  · intro hz
    have hReflRe : (1 - conj w).re = 1 - w.re := by simp
    have hReflIm : (1 - conj w).im = w.im := by simp
    exact hRight (1 - conj w) (by rw [hReflRe]; linarith only [le_of_not_ge hRe])
      (by rw [hReflRe]; linarith only [hlo]) (by simpa only [hReflIm] using hHeight)
      (mixedThetaContinuation_reflects Discriminant23GaloisField w hlo hhi hz)

/-- Both signed height bands of half-width √5/8 are zero-free throughout
the open critical strip for the two field continuations and the class character. -/
theorem discriminant23_height100_ne_zero_strip_band {w : ℂ}
    (hlo : 0 < w.re) (hhi : w.re < 1) (hHeight : (|w.im| - 100) ^ 2 ≤ 5 / 64) :
    mixedThetaContinuation Discriminant23GaloisField w ≠ 0 ∧
      mixedThetaContinuation (discriminant23QuadraticSubfield : Type) w ≠ 0 ∧
      discriminant23CharacterFold w ≠ 0 := by
  have hGalois : mixedThetaContinuation Discriminant23GaloisField w ≠ 0 := by
    by_cases hPos : 0 ≤ w.im
    · exact height100_galois_of_positive_band hlo hhi (by simpa only [abs_of_nonneg hPos] using hHeight)
    · intro hz
      have hOne : w ≠ 1 := by rintro rfl; norm_num at hhi
      have hZero : mixedThetaContinuation Discriminant23GaloisField (conj w) = 0 := by
        rw [continuation_conj_argument
          (mixedThetaContinuation_isDedekind Discriminant23GaloisField) hOne, hz, map_zero]
      exact height100_galois_of_positive_band (w := conj w)
        (by simpa only [conj_re] using hlo) (by simpa only [conj_re] using hhi)
        (by simpa only [conj_im, abs_of_nonpos (le_of_not_ge hPos)] using hHeight) hZero
  have hLift := (discriminant23_dedekind_zero_iff_base_or_character w hlo hhi).mpr
  exact ⟨hGalois, fun hz ↦ hGalois (hLift (.inl hz)), fun hz ↦ hGalois (hLift (.inr hz))⟩

#check @discriminant23_height100_ne_zero_strip_band
#print axioms discriminant23_height100_ne_zero_strip_band

end FieldTarget
