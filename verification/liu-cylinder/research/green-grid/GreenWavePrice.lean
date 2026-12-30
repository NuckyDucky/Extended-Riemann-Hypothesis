import GreenFourierPrice
import GreenFoldShift
import GreenWaveTransfer

/-! One measured target statistic corrects any transferred wave.
The remaining error is charged on the entire requested log interval. -/
noncomputable section
namespace GreenWavePrice
open MeasureTheory Set FieldTarget PrimeHorn PrimeHorn.AllRanks
open SuperZetaResearch.LiuComparison GreenWindowTensor
open GreenFourierPrice

variable {U V : ℝ}
abbrev signal := exactTraceReading

theorem signed (hu : 0 ≤ U) (hv : U ≤ V) :
    IntegrableOn signal (Icc U V) ∧ (∫ u in Icc U V, signal u) = net U V := by
  let p := fun u => max (signal u) 0
  let n := fun u => max (-signal u) 0
  have hp : IntegrableOn p (Icc U V) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact sextic_side_integrable sextic_reading_measurable (fun _ => rfl) hu
  have hn : IntegrableOn n (Icc U V) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact sextic_side_integrable (g := fun u => -signal u)
      sextic_reading_measurable.neg (fun _ => abs_neg _) hu
  have he : signal = fun u => p u - n u := by
    funext u
    unfold p n
    rcases le_total 0 (signal u) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [he]
  refine ⟨hp.sub hn,?_⟩
  rw [integral_sub hp hn, (masses hu hv).2,posBlock,negBlock,
    signed_disk_volume_eq sextic_reading_measurable,
    signed_disk_volume_eq (g := fun u => -signal u) sextic_reading_measurable.neg]

theorem match_price (P : PlaceChoices) (hu : 0 ≤ U) (hv : U ≤ V) :
    J U V signal = area P U V := by
  rw [J, (signed hu hv).2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv,
    GreenFoldShift.total hu hv, read_area P hu hv, (masses hu hv).1]

def bias (U V : ℝ) (f : ℝ → ℝ) := (net U V - ∫ u in Icc U V, f u)/(V-U)
def centered (U V : ℝ) (f : ℝ → ℝ) (u : ℝ) := f u + bias U V f

theorem fix_mean (hu : 0 ≤ U) (hv : U < V) (f : ℝ → ℝ) (hf : IntegrableOn f (Icc U V)) :
    IntegrableOn (centered U V f) (Icc U V) ∧
    (∫ u in Icc U V, signal u) = ∫ u in Icc U V, centered U V f u := by
  have hc : IntegrableOn (fun _ : ℝ => bias U V f) (Icc U V) :=
    integrableOn_const measure_Icc_lt_top.ne
  refine ⟨hf.add hc,?_⟩
  unfold centered
  rw [(signed hu hv.le).2,integral_add hf hc, setIntegral_const,
    Real.volume_real_Icc_of_le hv.le,smul_eq_mul,bias,mul_div_cancel₀ _ (sub_pos.mpr hv).ne']
  ring

theorem price (P : PlaceChoices) (hu : 0 ≤ U) (hv : U < V) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Icc U V))
    (hs : IntegrableOn (fun u => (signal u - centered U V f u)^2) (Icc U V)) :
    |area P U V - J U V (centered U V f)| ≤
      Real.sqrt ((V-U)*∫ u in Icc U V, (signal u - centered U V f u)^2) / 2 := by
  obtain ⟨hc,he⟩ := fix_mean hu hv f hf
  rw [← match_price P hu hv.le]
  exact bound signal _ hv.le (signed hu hv.le).1 hc he hs

theorem reverse (P : PlaceChoices) (hu : 0 ≤ U) (hv : U < V) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Icc U V))
    (hs : IntegrableOn (fun u => (signal u - centered U V f u)^2) (Icc U V))
    {B : ℝ} (bad : B < area P U V) (cheap : J U V (centered U V f) ≤ B) :
    4*(B-J U V (centered U V f))^2 <
      (V-U)*∫ u in Icc U V, (signal u - centered U V f u)^2 := by
  have h := (le_abs_self _).trans (price P hu hv f hf hs)
  have hh : 2*(B-J U V (centered U V f)) <
      Real.sqrt ((V-U)*∫ u in Icc U V, (signal u - centered U V f u)^2) := by
    linarith only [h,bad]
  have hq := (Real.lt_sqrt (by linarith only [cheap] :
    0 ≤ 2*(B-J U V (centered U V f)))).mp hh
  linarith only [hq]

#print axioms signed
#print axioms match_price
#print axioms fix_mean
#print axioms price
#print axioms reverse
end GreenWavePrice
