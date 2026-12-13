import SharpPairs
import FarContinuity

namespace FieldTarget.PrimePairs
open DyadicPrimeWindow Finset Filter Real
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

/-- All late windows with right endpoint between U and twice U admit both
bounds simultaneously. In particular we need not choose a different width
when transferring to the preceding twice-square block. -/
theorem SharpScore.same_window (h : SharpScore (weight K L))
    {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1/2) :
    ∀ᶠ U : ℝ in atTop, ∀ V : ℝ, U ≤ V → V ≤ (1+1)*U →
      positiveAreaCellSum (score (weight K L)) (1/2) U V ≤ exp (κ*U) ∧
      positiveAreaCellSum (blockScore K L) (1/2) U V ≤ exp (κ*U) := by
  let D := 16 * degreeSum K L
  have hd : 0 ≤ D := by unfold D degreeSum; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ), h.square (show 0 < κ/2 by positivity)
    (by linarith), absorb_diagonal (D+1) 1 κ one_pos hk] with U hu hs hb V hv hv'
  have hu0 := zero_le_one.trans hu
  have he := (weighted_square_mono (weight K L) hu0 hv hv').trans hs
  have ha : positiveAreaCellSum (score (weight K L)) (1/2) U V ≤
      (V-U)/2 + ∑ m ∈ cells U V, mass U V m * (score (weight K L) m)^2 := by
    rw [← total_width hu0 hv, sum_div, ← sum_add_distrib]
    exact sum_le_sum fun m hm => cell_young (sub_nonneg.mp (clip_bounds hu0 hm).2.2.2) _
  have hdiff := square_block_area_error K L hu0 hv
  let W := (1+1)*U
  have hw : 1 ≤ W := by unfold W; linarith
  have hD : D*V+1 ≤ (D+1)*W := by
    linarith only [mul_le_mul_of_nonneg_left (show V ≤ W from hv') hd, hw]
  have hdv := mul_nonneg hd (hu0.trans hv)
  have hsq : 1+(D*V)^2 ≤ 1/2 + ((D+1)*W)^2 := by
    linarith only [hdv,pow_le_pow_left₀ (by linarith only [hdv] : 0 ≤ D*V+1) hD 2]
  have hcost := mul_le_mul hsq (sub_le_sub hv' (le_refl U))
    (sub_nonneg.mpr hv) (show 0 ≤ 1/2+((D+1)*W)^2 by positivity)
  have hscore : positiveAreaCellSum (score (weight K L)) (1/2) U V +
      (1/2+(D*V)^2)*(V-U) ≤ exp (κ*U) := by
    change (1/2+((D+1)*W)^2)*(W-U)+exp (κ/2*U) ≤ _ at hb
    change (1+(D*V)^2)*(V-U) ≤ (1/2+((D+1)*W)^2)*(W-U) at hcost
    linarith only [ha,he,hcost,hb]
  have hpos := mul_nonneg (show 0 ≤ 1/2+(D*V)^2 by positivity) (sub_nonneg.mpr hv)
  refine ⟨(le_add_of_nonneg_right hpos).trans hscore, ?_⟩
  unfold D at hscore
  linarith only [hscore,(abs_le.mp hdiff).1]

theorem SharpScore.same_width (h : SharpScore (weight K L))
    {κ : ℝ} (hk : 0 < κ) (hk' : κ < 1/2) :
    ∀ᶠ U : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      positiveAreaCellSum (score (weight K L)) (1/2) U ((1+δ)*U) ≤ exp (κ*U) ∧
      positiveAreaCellSum (blockScore K L) (1/2) U ((1+δ)*U) ≤ exp (κ*U) := by
  filter_upwards [eventually_ge_atTop (0:ℝ), h.same_window hk hk'] with U hu hb δ hd hd'
  exact hb _ (le_mul_of_one_le_left hu (by linarith))
    (mul_le_mul_of_nonneg_right (by linarith) hu)

end FieldTarget.PrimePairs
#print axioms FieldTarget.PrimePairs.SharpScore.same_window
#print axioms FieldTarget.PrimePairs.SharpScore.same_width
