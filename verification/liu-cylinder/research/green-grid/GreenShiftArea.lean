import GreenShift
import PrimeHornOutsideIn

/-! One-step reuse, keeping the same orientation over the whole window. -/
namespace GreenShiftArea
open GreenShift PrimeHorn FieldTarget SuperZetaResearch.LiuComparison
open MeasureTheory intervalIntegral
noncomputable section

def I (g : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  let f := fun u => max (g u) 0
  (∫ u in a..min (a+t) b, f u) +
    ∫ u in min (a+t) b..b, max (f u - rho t * f (u-t)) 0

def Imin (a b t : ℝ) : ℝ :=
  min (I exactTraceReading a b t) (I (fun u => -exactTraceReading u) a b t)

theorem short (g : ℝ → ℝ) {a b t : ℝ} (h : b ≤ a+t) :
    I g a b t = ∫ u in a..b, max (g u) 0 := by
  simp [I, min_eq_right h]

/-- Only the translated prefix can be reused. -/
theorem long {g : ℝ → ℝ} (hg : Measurable g)
    (he : ∀ u, |g u| = |exactTraceReading u|)
    {a b t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hl : a+t ≤ b) :
    let f := fun u => max (g u) 0
    (∫ u in a..b, f u) - rho t * (∫ u in a..b-t, f u) ≤ I g a b t ∧
      I g a b t ≤ ∫ u in a..b, f u := by
  let f := fun u => max (g u) 0
  have hi {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : IntervalIntegrable f volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (sextic_side_integrable hg he hx)
  have h1 := hi ha (show a ≤ a+t by linarith)
  have h2 := hi (add_nonneg ha ht.le) hl
  have h3 := hi ha (show a ≤ b-t by linarith)
  have hh : IntervalIntegrable (fun u => f (u-t)) volume (a+t) b := by
    simpa only [sub_add_cancel] using h3.comp_sub_right t
  have h4 := hh.const_mul (rho t)
  have h5 := h2.sub h4
  have h6 : IntervalIntegrable (fun u => max (f u - rho t * f (u-t)) 0) volume (a+t) b :=
    ⟨Integrable.pos_part h5.1, Integrable.pos_part h5.2⟩
  have lo := integral_mono_on hl h5 h6 (fun _ _ => le_max_left _ _)
  have up := integral_mono_on hl h6 h2 (fun u _ =>
    max_le (sub_le_self _ (mul_nonneg (rho_pos t).le (le_max_right _ _))) (le_max_right _ _))
  change (∫ u in a+t..b, f u - rho t * f (u-t)) ≤ _ at lo
  rw [integral_sub h2 h4, intervalIntegral.integral_const_mul,
    integral_comp_sub_right, add_sub_cancel_right] at lo
  dsimp only [I]
  rw [min_eq_left hl]
  rw [← integral_add_adjacent_intervals h1 h2]
  exact ⟨by rw [add_sub_assoc]; exact add_le_add_right lo _, add_le_add_right up _⟩

theorem side_bounds {g : ℝ → ℝ} (hg : Measurable g)
    (he : ∀ u, |g u| = |exactTraceReading u|) (side : ℝ)
    {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) :
    (1 - rho t) * signedDiskVolume side g a b ≤ I g a b t ∧
      I g a b t ≤ signedDiskVolume side g a b := by
  rw [signed_disk_volume_eq hg, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  rcases le_total b (a+t) with hs | hl
  · rw [short g hs]
    have hn : 0 ≤ ∫ u in a..b, max (g u) 0 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => le_max_right _ _)
    exact ⟨mul_le_of_le_one_left hn (sub_le_self _ (rho_pos t).le), le_rfl⟩
  · have h := long hg he ha ht hl
    have hi : IntervalIntegrable (fun u => max (g u) 0) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (sextic_side_integrable hg he ha)
    have hsub := integral_mono_interval (le_refl a) (show a ≤ b-t by linarith)
      (sub_le_self b ht.le) (Filter.Eventually.of_forall fun _ => le_max_right _ _) hi
    rw [sub_mul, one_mul]
    exact ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_left hsub (rho_pos t).le) _).trans h.1, h.2⟩

theorem bounds {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) :
    (1 - rho t) * min (posBlock a b) (negBlock a b) ≤ Imin a b t ∧
      Imin a b t ≤ min (posBlock a b) (negBlock a b) := by
  have hp := side_bounds sextic_reading_measurable (fun _ => rfl) 1 ha hab ht
  have hn := side_bounds (g := fun u => -exactTraceReading u) sextic_reading_measurable.neg
    (fun u => abs_neg _) (-1) ha hab ht
  rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr (rho_lt_one ht).le)]
  exact ⟨min_le_min hp.1 hn.1, min_le_min hp.2 hn.2⟩

#print axioms short
#print axioms long
#print axioms side_bounds
#print axioms bounds
end
end GreenShiftArea
