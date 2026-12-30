import GreenShiftArea
import GreenWindowTensor

noncomputable section
namespace GreenPhaseTransfer
open GreenShift PrimeHorn PrimeHorn.AllRanks FieldTarget SuperZetaResearch.LiuComparison
open MeasureTheory intervalIntegral

def E (a b t : ℝ) :=
  ∫ u in a..b, |exactTraceReading (u+t) - rho t * exactTraceReading u|

theorem arithmetic (a b t : ℝ) :
    E a b t = ∫ u in a..b, rho t * Real.exp (-u/2) * |A (u+t) - A u| := by
  simp only [E, abs_error]

private def delta (g : ℝ → ℝ) (t u : ℝ) :=
  max (g (u+t)) 0 - rho t * max (g u) 0

private theorem split_abs (x y : ℝ) :
    |x-y| = |max x 0 - max y 0| + |max (-x) 0 - max (-y) 0| := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · simp [max_eq_left hx, max_eq_left hy, max_eq_right (neg_nonpos.mpr hx),
      max_eq_right (neg_nonpos.mpr hy)]
  · rw [max_eq_left hx, max_eq_right hy, max_eq_right (neg_nonpos.mpr hx),
      max_eq_left (neg_nonneg.mpr hy), sub_zero, zero_sub, neg_neg,
      abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (by linarith : 0 ≤ x-y)]
    ring
  · rw [max_eq_right hx, max_eq_left hy, max_eq_left (neg_nonneg.mpr hx),
      max_eq_right (neg_nonpos.mpr hy), sub_zero, zero_sub, abs_neg, abs_neg,
      abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by linarith : x-y ≤ 0)]
    ring
  · rw [max_eq_right hx, max_eq_right hy, max_eq_left (neg_nonneg.mpr hx),
      max_eq_left (neg_nonneg.mpr hy), sub_self, abs_zero, zero_add,
      show -x - -y = -(x-y) by ring, abs_neg]

variable {a b t : ℝ}

private theorem side {g : ℝ → ℝ} (hg : Measurable g)
    (he : ∀ u, |g u| = |exactTraceReading u|) (s : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) :
    IntervalIntegrable (delta g t) volume a b ∧
    |signedDiskVolume s g (a+t) (b+t) - rho t * signedDiskVolume s g a b| ≤
      ∫ u in a..b, |delta g t u| := by
  let f := fun u => max (g u) 0
  have hi {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : IntervalIntegrable f volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (sextic_side_integrable hg he hx)
  have hab' : a+t ≤ b+t := by linarith
  have h1 : IntervalIntegrable (fun u => f (u+t)) volume a b := by
    simpa only [add_sub_cancel_right] using (hi (add_nonneg ha ht) hab').comp_add_right t
  have h2 := (hi ha hab).const_mul (rho t)
  refine ⟨h1.sub h2, ?_⟩
  have H : |∫ u in a..b, f (u+t) - rho t * f u| ≤ ∫ u in a..b, |delta g t u| :=
    abs_integral_le_integral_abs hab
  rw [integral_sub h1 h2, integral_comp_add_right, intervalIntegral.integral_const_mul] at H
  rw [signed_disk_volume_eq hg, signed_disk_volume_eq hg, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab',
    ← intervalIntegral.integral_of_le hab]
  exact H

theorem both (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) :
    |posBlock (a+t) (b+t) - rho t * posBlock a b| +
    |negBlock (a+t) (b+t) - rho t * negBlock a b| ≤ E a b t := by
  have hp := side sextic_reading_measurable (fun _ => rfl) 1 ha hab ht
  have hn := side (g := fun u => -exactTraceReading u) sextic_reading_measurable.neg
    (fun u => abs_neg _) (-1) ha hab ht
  refine (add_le_add hp.2 hn.2).trans (le_of_eq ?_)
  rw [← integral_add hp.1.abs hn.1.abs]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [delta]
  rw [split_abs (exactTraceReading (u+t)) (rho t * exactTraceReading u),
    ← mul_neg, mul_max_of_nonneg _ _ (rho_pos t).le, mul_max_of_nonneg _ _ (rho_pos t).le]
  simp

private theorem min_bound (x y z w : ℝ) :
    |min x y - min z w| ≤ |x-z| + |y-w| := by
  have h := abs_le.mp (le_rfl : |x-z| ≤ |x-z|)
  have k := abs_le.mp (le_rfl : |y-w| ≤ |y-w|)
  have p := abs_nonneg (x-z)
  have q := abs_nonneg (y-w)
  rw [abs_le]
  rcases le_total x y with h1 | h1 <;> rcases le_total z w with h2 | h2 <;>
    simp only [min_eq_left h1, min_eq_right h1, min_eq_left h2, min_eq_right h2] <;> constructor <;> linarith

theorem transfer (P : PlaceChoices) (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) :
    |area P (a+t) (b+t) - rho t * area P a b| ≤ E a b t := by
  rw [area_eq_full_window P (add_nonneg ha ht) (by linarith : a+t ≤ b+t),
    area_eq_full_window P ha hab, mul_min_of_nonneg _ _ (rho_pos t).le]
  exact (min_bound _ _ _ _).trans (both ha hab ht)

#print axioms arithmetic
#print axioms both
#print axioms transfer
end GreenPhaseTransfer
