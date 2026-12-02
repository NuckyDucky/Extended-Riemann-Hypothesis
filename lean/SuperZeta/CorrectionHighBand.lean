import SuperZeta.QuarterLine.QuartetBandDominance

/-! The same first squared root governs the entire relative Mellin term at high inputs. -/
namespace SuperZeta.CorrectionHighBand

open Complex QuartetBandDominance QuartetLeading QuartetShiftContinuation
noncomputable section

/-- The exact ordinary-zeta factor in the decomposition grows at most linearly in this band. -/
theorem reference_bound {s : ℂ} (hl : 7/32 ≤ s.re) (hr : s.re ≤ 9/32)
    (ht : 100 ≤ s.im) :
    ‖Spectrum.riemannFactor s * riemannZeta (2*s)‖ ≤ 36*s.im + 48 := by
  have hp : 0 ≤ s.re := by linarith
  have hi : 0 ≤ s.im := by linarith
  have hs : ‖s‖ ≤ s.im + 1 := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg hp, abs_of_nonneg hi] at h
    linarith
  have h2r : (2*s).re = 2*s.re := by simp [mul_re]
  have h2i : (2*s).im = 2*s.im := by simp [mul_im]
  have hz := band_zeta (w := 2*s) (by rw [h2r]; linarith)
    (by rw [h2r]; linarith) (by rw [h2i]; linarith)
  rw [norm_mul, Complex.norm_ofNat] at hz
  have htwo : ‖(2:ℂ)^(2*s)‖ ≤ 2 := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2)]
    change (2:ℝ)^((2*s).re) ≤ 2
    rw [h2r]
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show 2*s.re ≤ 1 by linarith))
  have hshift : ‖(2:ℂ)^(2*s)-1‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith
  have hfactor : ‖Spectrum.riemannFactor s‖ ≤ 6 := by
    unfold Spectrum.riemannFactor
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have hpi : ‖(Real.pi:ℂ)^(-(2*s))‖ ≤ 1 := by
      simpa only [neg_mul] using band_pi hp
    calc
      _ ≤ (2*1)*3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpi (by norm_num))
          hshift (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  calc
    _ ≤ 6*(2+3*(2*‖s‖)) := by
      rw [norm_mul]
      exact mul_le_mul hfactor hz (norm_nonneg _) (by norm_num)
    _ ≤ _ := by linarith

/-- The entire relative Mellin term at coupling one is within 1/64 of the
growing first quartet term, measured relative to that term. -/
theorem relative_error {s : ℂ} (hl : 7/32 ≤ s.re) (hr : s.re ≤ 9/32)
    (ht : 100 ≤ s.im) :
    ‖Reference.entireCorrection 1 s / (upper 0)^(-2*s) - 1‖ < (1/64:ℝ) := by
  let L := first^(-2*s)
  let D := Spectrum.riemannFactor s * riemannZeta (2*s)
  let J := Reference.entireCorrection 1 s
  have hlow := band_leading_lower hr (show 0 ≤ s.im by linarith)
  have hp : 0 < ‖L‖ := lt_of_lt_of_le (by positivity) hlow
  have hn : L ≠ 0 := norm_pos_iff.mp hp
  have he : 1 ≤ Real.exp (11*s.im/10) := Real.one_le_exp (by linarith)
  have hm : 70*(s.im+2)*Real.exp (11*s.im/10) < (1/128:ℝ)*‖L‖ := by
    have h := mul_lt_mul_of_pos_right (QuarterScalar.band_margin ht)
      (Real.exp_pos (11*s.im/10))
    rw [← Real.exp_add, show 3*s.im/20+11*s.im/10=5*s.im/4 by ring] at h
    linarith
  have hd : ‖D‖ < (1/128:ℝ)*‖L‖ := by
    apply lt_of_le_of_lt (reference_bound hl hr ht) _
    apply lt_of_le_of_lt _ hm
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 70*(s.im+2) by linarith)
    linarith
  have hz := (band_absolute_error hl hr ht).trans_lt hm
  have hj : J-L = (UnitSpectrum.continuation s - L) - D := by
    simp only [J, D, UnitSpectrum.continuation]
    ring
  change ‖J / L - 1‖ < _
  rw [show J / L - 1 = (J-L)/L by field_simp, norm_div, div_lt_iff₀ hp, hj]
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- Nonvanishing concerns the entire relative term itself. -/
theorem nonzero {s : ℂ} (hl : 7/32 ≤ s.re) (hr : s.re ≤ 9/32)
    (ht : 100 ≤ s.im) : Reference.entireCorrection 1 s ≠ 0 := by
  intro h
  have he := relative_error hl hr ht
  rw [h, zero_div, zero_sub, norm_neg, norm_one] at he
  norm_num at he

/-- In the high band the ordinary zero test can use the actual quotient Z/J. -/
theorem quotient_eq_one_iff_riemann_zero {s : ℂ} (hl : 7/32 ≤ s.re) (hr : s.re ≤ 9/32)
    (ht : 100 ≤ s.im) :
    UnitSpectrum.continuation s / Reference.entireCorrection 1 s = 1 ↔ riemannZeta (2*s) = 0 :=
  (div_eq_one_iff_eq (nonzero hl hr ht)).trans
    (UnitSpectrum.equality_iff_riemann_zero (by linarith) (by linarith)).2

#print axioms reference_bound
#print axioms relative_error
#print axioms nonzero
#print axioms quotient_eq_one_iff_riemann_zero

end
end SuperZeta.CorrectionHighBand
