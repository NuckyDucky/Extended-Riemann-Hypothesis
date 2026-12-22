import GreenShiftArea

/-! Reuse after folding both signs to one magnitude. All arithmetic differences
are kept signed until the two complete windows have been subtracted. -/
namespace GreenFoldShift
open GreenShift GreenShiftArea PrimeHorn FieldTarget SuperZetaResearch.LiuComparison
open MeasureTheory intervalIntegral
noncomputable section

def Iabs (a b t : ℝ) := I (fun u => |exactTraceReading u|) a b t

def error (t u : ℝ) := rho t * Real.exp (-(u-t)/2) * |A u - A (u-t)|

private abbrev g := exactTraceReading
private def plus (u : ℝ) := max (g u) 0
private def minus (u : ℝ) := max (-g u) 0

private theorem split (u : ℝ) : |g u| = plus u + minus u := by
  unfold plus minus
  rcases le_total 0 (g u) with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]

private theorem parts {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable plus volume a b ∧ IntervalIntegrable minus volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
      intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact ⟨sextic_side_integrable sextic_reading_measurable (fun _ => rfl) ha,
    sextic_side_integrable (g := fun u => -g u) sextic_reading_measurable.neg
      (fun u => abs_neg _) ha⟩

private theorem int_g {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable g volume a b := by
  have e : g = fun u => plus u - minus u := by
    funext u
    unfold plus minus
    rcases le_total 0 (g u) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  rw [e]
  exact (parts ha hab).1.sub (parts ha hab).2

private theorem int_split {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, |g u|) = (∫ u in a..b, plus u) + ∫ u in a..b, minus u := by
  simp_rw [split]
  exact integral_add (parts ha hab).1 (parts ha hab).2

theorem total {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, |exactTraceReading u|) = posBlock a b + negBlock a b := by
  rw [posBlock, negBlock, signed_disk_volume_eq sextic_reading_measurable,
    signed_disk_volume_eq (g := fun u => -g u) sextic_reading_measurable.neg,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
  exact int_split ha hab

private theorem abs_max_zero (x : ℝ) : max |x| 0 = |x| := max_eq_left (abs_nonneg x)

theorem bounds {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) :
    (1-rho t) * (posBlock a b + negBlock a b) ≤ Iabs a b t ∧
      Iabs a b t ≤ posBlock a b + negBlock a b := by
  have h := side_bounds (g := fun u => |exactTraceReading u|)
    sextic_reading_measurable.abs (fun _ => abs_abs _) 1 ha hab ht
  rw [signed_disk_volume_eq sextic_reading_measurable.abs, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab] at h
  simp only [abs_max_zero, total ha hab] at h
  exact h

theorem innovation (u t : ℝ) :
    max (|exactTraceReading (u+t)| - rho t * |exactTraceReading u|) 0 ≤
      rho t * Real.exp (-u/2) * |A (u+t) - A u| := by
  rw [← GreenShift.abs_error]
  apply max_le _ (abs_nonneg _)
  have h := abs_add_le (g (u+t) - rho t * g u) (rho t * g u)
  rw [sub_add_cancel, abs_mul (rho t), abs_of_pos (rho_pos t)] at h
  exact sub_le_iff_le_add.mpr h

private def fresh (f : ℝ → ℝ) (t u : ℝ) := max (f u - rho t * f (u-t)) 0
private def mag (u : ℝ) := |g u|

private theorem int_diff {a b t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hl : a+t ≤ b)
    {f : ℝ → ℝ} (hi : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → IntervalIntegrable f volume x y) :
    IntervalIntegrable (fun u => f u - rho t * f (u-t)) volume (a+t) b := by
  have hx := hi ha (show a ≤ b-t by linarith)
  have hs : IntervalIntegrable (fun u => f (u-t)) volume (a+t) b := by
    simpa only [sub_add_cancel] using hx.comp_sub_right t
  exact (hi (add_nonneg ha ht.le) hl).sub (hs.const_mul _)

private theorem int_fresh {a b t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hl : a+t ≤ b)
    {f : ℝ → ℝ} (hi : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → IntervalIntegrable f volume x y) :
    IntervalIntegrable (fresh f t) volume (a+t) b := by
  have h := int_diff ha ht hl hi
  exact ⟨Integrable.pos_part h.1, Integrable.pos_part h.2⟩

private theorem fold_le (u t : ℝ) :
    fresh mag t u ≤ fresh plus t u + fresh minus t u := by
  unfold fresh mag
  rw [split, split, mul_add]
  apply max_le
  · linarith only [le_max_left (plus u - rho t * plus (u-t)) 0,
      le_max_left (minus u - rho t * minus (u-t)) 0]
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem le_sides {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) :
    Iabs a b t ≤ I exactTraceReading a b t + I (fun u => -exactTraceReading u) a b t := by
  rcases le_total b (a+t) with hs | hl
  · rw [Iabs, short _ hs, short _ hs, short _ hs]
    simp only [abs_max_zero]
    exact (int_split ha hab).le
  have hp := int_fresh ha ht hl (f := plus) (fun h k => (parts h k).1)
  have hn := int_fresh ha ht hl (f := minus) (fun h k => (parts h k).2)
  have hm := int_fresh ha ht hl (f := mag) (fun h k => (int_g h k).abs)
  have hle : (∫ u in a+t..b, fresh mag t u) ≤
      ∫ u in a+t..b, fresh plus t u + fresh minus t u :=
    integral_mono_on hl hm (hp.add hn) (fun u _ => fold_le u t)
  rw [integral_add hp hn] at hle
  simp only [Iabs, I, min_eq_left hl, abs_max_zero]
  rw [add_add_add_comm]
  exact add_le_add (int_split ha (by linarith : a ≤ a+t)).le hle

theorem le_error {a b t : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (ht : 0 < t) :
    Iabs a b t ≤ (∫ u in a..min (a+t) b, |exactTraceReading u|) +
      ∫ u in min (a+t) b..b, error t u := by
  simp only [Iabs, I, abs_max_zero]
  apply add_le_add le_rfl
  rcases le_total b (a+t) with hs | hl
  · simp [min_eq_right hs]
  rw [min_eq_left hl]
  have eq (u : ℝ) : error t u = |g u - rho t * g (u-t)| := by
    simpa only [sub_add_cancel, error, g] using (GreenShift.abs_error (u-t) t).symm
  have hi : IntervalIntegrable (error t) volume (a+t) b := by
    rw [funext eq]
    exact (int_diff ha ht hl (f := g) int_g).abs
  have hm := int_fresh ha ht hl (f := mag) (fun h k => (int_g h k).abs)
  apply integral_mono_on hl hm hi
  intro u _
  simpa only [sub_add_cancel, fresh, mag, g, error] using innovation (u-t) t

#print axioms total
#print axioms bounds
#print axioms innovation
#print axioms le_sides
#print axioms le_error
end
end GreenFoldShift
