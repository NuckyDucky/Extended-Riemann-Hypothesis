import TwoCutoffRamp

/-! Subtract the ramp at twice the cutoff with coefficient one half. In
logarithmic coordinates the subtraction multiplies the ordinary ramp's
transform by `1 - 2^(s-1)`. -/

namespace RampPrimeWindow

open Complex MeasureTheory Set

noncomputable section

/-- The argument `f` is the coefficient of the negative logarithmic
derivative. The two-cutoff sum uses its opposite sign. -/
def logTwoCutoffRamp (f : ℕ → ℝ) (u : ℝ) : ℝ :=
  logCenteredRamp f 0 u -
    Real.exp (-(1 / 2 : ℝ) * Real.log 2) * logCenteredRamp f 0 (u + Real.log 2)

private theorem centeredRamp_neg (f : ℕ → ℝ) (x : ℝ) :
    centeredRamp (fun n ↦ -f n) 0 x = -centeredRamp f 0 x := by
  simp only [centeredRamp_eq_sum, zero_mul, sub_zero, mul_neg, neg_mul,
    Finset.sum_neg_distrib]

theorem logTwoCutoffRamp_eq (f : ℕ → ℝ) (u : ℝ) :
    logTwoCutoffRamp f u =
      twoCutoffRamp (fun n ↦ -f n) (Real.exp u) * Real.exp (-(1 / 2 : ℝ) * u) := by
  let ℓ := Real.log 2
  have hx : Real.exp (u + ℓ) = 2 * Real.exp u := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hweight : Real.exp (-(1 / 2 : ℝ) * ℓ) * Real.exp (-(1 / 2 : ℝ) * (u + ℓ)) =
      (1 / 2) * Real.exp (-(1 / 2 : ℝ) * u) := by
    rw [← Real.exp_add, show -(1 / 2 : ℝ) * ℓ + -(1 / 2 : ℝ) * (u + ℓ) =
      -ℓ + -(1 / 2 : ℝ) * u by ring, Real.exp_add, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  change centeredRamp f 0 (Real.exp u) * Real.exp (-(1 / 2 : ℝ) * u) -
    Real.exp (-(1 / 2 : ℝ) * ℓ) *
      (centeredRamp f 0 (Real.exp (u + ℓ)) * Real.exp (-(1 / 2 : ℝ) * (u + ℓ))) = _
  rw [hx, twoCutoffRamp, centeredRamp_neg, centeredRamp_neg]
  linear_combination -centeredRamp f 0 (2 * Real.exp u) * hweight

theorem logTwoCutoffRamp_measurable (f : ℕ → ℝ) : Measurable (logTwoCutoffRamp f) :=
  (logCenteredRamp_measurable f 0).sub
    (((logCenteredRamp_measurable f 0).comp (measurable_id.add_const _)).const_mul _)

theorem logTwoCutoffRamp_growth {f : ℕ → ℝ} {B : ℝ} (hB : 0 < B) (hf : ∀ n, |f n| ≤ B) :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |logTwoCutoffRamp f u| ≤ C * Real.exp (2 * u) := by
  let ℓ := Real.log 2
  let a := Real.exp (-(1 / 2 : ℝ) * ℓ)
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by norm_num)
  have ha : 0 ≤ a := (Real.exp_pos _).le
  obtain ⟨C, hC⟩ := logCenteredRamp_growth hB hf 0
  refine ⟨C + a * C * Real.exp (2 * ℓ), fun u hu ↦ ?_⟩
  change |logCenteredRamp f 0 u - a * logCenteredRamp f 0 (u + ℓ)| ≤ _
  calc
    _ ≤ |logCenteredRamp f 0 u| + a * |logCenteredRamp f 0 (u + ℓ)| := by
      simpa only [abs_mul, abs_of_nonneg ha] using
        abs_sub (logCenteredRamp f 0 u) (a * logCenteredRamp f 0 (u + ℓ))
    _ ≤ C * Real.exp (2 * u) + a * (C * Real.exp (2 * (u + ℓ))) :=
      add_le_add (hC u hu) (mul_le_mul_of_nonneg_left (hC _ (add_nonneg hu hℓ)) ha)
    _ = _ := by rw [mul_add, Real.exp_add]; ring

/-- The multiplier supplied by taking the two cutoffs. -/
def twoCutoffMultiplier (s : ℂ) : ℂ := 1 - exp ((s - 1) * (Real.log 2 : ℝ))

theorem logTwoCutoffRamp_laplace_of_hasSum {f : ℕ → ℝ} {z F : ℂ}
    (hs : 1 < (z + ((1 / 2 : ℝ) : ℂ)).re)
    (hF : LSeriesHasSum (coefficients f) (z + ((1 / 2 : ℝ) : ℂ)) F) :
    let s := z + ((1 / 2 : ℝ) : ℂ)
    ∫ u in Ioi (0 : ℝ), (logTwoCutoffRamp f u : ℂ) * exp (-z * u) =
      twoCutoffMultiplier s * (F / (s * (s - 1))) := by
  dsimp only
  let ℓ := Real.log 2
  let a := Real.exp (-(1 / 2 : ℝ) * ℓ)
  let s := z + ((1 / 2 : ℝ) : ℂ)
  let g : ℝ → ℂ := fun u ↦ (logCenteredRamp f 0 u : ℂ) * exp (-z * u)
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by norm_num)
  have hSub : Ioi ℓ ⊆ Ioi (0 : ℝ) := fun _ h ↦ hℓ.trans_lt h
  have hInt : IntegrableOn g (Ioi 0) :=
    logUncenteredRamp_laplace_integrable_of_hasSum hs hF
  have hTranslate : MeasurePreserving (fun u : ℝ ↦ u + ℓ) volume volume :=
    measurePreserving_add_right volume ℓ
  have hEmbed : MeasurableEmbedding (fun u : ℝ ↦ u + ℓ) :=
    (Homeomorph.addRight ℓ).measurableEmbedding
  have hPreimage : (fun u : ℝ ↦ u + ℓ) ⁻¹' Ioi ℓ = Ioi (0 : ℝ) := by
    ext u
    simp
  have hShiftInt : IntegrableOn (fun u : ℝ ↦ g (u + ℓ)) (Ioi 0) := by
    rw [← hPreimage]
    exact (hTranslate.integrableOn_comp_preimage hEmbed).2 (hInt.mono_set hSub)
  have hShiftIntegral : (∫ u in Ioi (0 : ℝ), g (u + ℓ)) = ∫ u in Ioi 0, g u := by
    have hMapped := hTranslate.setIntegral_preimage_emb hEmbed g (Ioi ℓ)
    rw [hPreimage] at hMapped
    rw [hMapped]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hSub
    intro u hu
    have huℓ : u ≤ ℓ := le_of_not_gt hu.2
    have hExp : Real.exp u ≤ 2 :=
      (Real.exp_le_exp.mpr huℓ).trans_eq (Real.exp_log (by norm_num))
    simp only [g, logCenteredRamp, centeredRamp_vanish_before_two f hExp, zero_mul, ofReal_zero]
  have hFactor : (a : ℂ) * exp (z * ℓ) = exp ((s - 1) * ℓ) := by
    rw [show (a : ℂ) = exp ((-(1 / 2 : ℝ) * ℓ : ℝ) : ℂ) from ofReal_exp _,
      ← exp_add]
    congr 1
    dsimp only [s]
    push_cast
    ring
  have hPointwise (u : ℝ) :
      (logTwoCutoffRamp f u : ℂ) * exp (-z * u) =
        g u - exp ((s - 1) * ℓ) * g (u + ℓ) := by
    have hShift (t : ℝ) :
        ((logCenteredRamp f 0 (t + ℓ) : ℂ) * exp (-z * t)) = exp (z * ℓ) * g (t + ℓ) := by
      dsimp only [g]
      rw [mul_left_comm, ← exp_add]
      congr 2
      push_cast
      ring
    simp only [logTwoCutoffRamp, ofReal_sub, ofReal_mul, sub_mul, mul_assoc]
    change g u - (a : ℂ) * ((logCenteredRamp f 0 (u + ℓ) : ℂ) * exp (-z * u)) = _
    rw [hShift, ← mul_assoc, hFactor]
    simp only [sub_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ hPointwise u),
    integral_sub hInt (hShiftInt.const_mul _), integral_const_mul, hShiftIntegral]
  have hMellin := logCenteredRamp_laplace_of_hasSum (c := 0) hs hF
  simp only [ofReal_zero, zero_mul, sub_zero] at hMellin
  change (∫ u in Ioi (0 : ℝ), g u) - exp ((s - 1) * ℓ) *
    (∫ u in Ioi (0 : ℝ), g u) = _
  rw [show (∫ u in Ioi (0 : ℝ), g u) = F / (s * (s - 1)) from hMellin]
  change F / (s * (s - 1)) - exp ((s - 1) * ℓ) * (F / (s * (s - 1))) =
    twoCutoffMultiplier s * (F / (s * (s - 1)))
  simp only [twoCutoffMultiplier, ℓ, sub_mul, one_mul]

#print axioms logTwoCutoffRamp_eq
#print axioms logTwoCutoffRamp_growth
#print axioms logTwoCutoffRamp_laplace_of_hasSum

end
end RampPrimeWindow
