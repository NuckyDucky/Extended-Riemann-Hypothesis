import GreenFoldShift
import GreenJoin

/-! The exact charge for requiring a sign match between predecessor and target. -/
namespace GreenFoldReversal
open GreenShift GreenShiftArea GreenFoldShift PrimeHorn SuperZetaResearch.LiuComparison
open MeasureTheory intervalIntegral
open private g plus minus parts int_g int_split abs_max_zero fresh mag int_fresh from GreenFoldShift
noncomputable section

theorem pointwise (x y : ℝ) :
    max (max x 0 - max y 0) 0 + max (max (-x) 0 - max (-y) 0) 0 =
      max (|x| - |y|) 0 + GreenJoin.fee x y := by
  unfold GreenJoin.fee
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy),
      max_eq_left hx, max_eq_left hy, max_eq_right (neg_nonpos.mpr hx),
      max_eq_right (neg_nonpos.mpr hy)]
    simp
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, max_eq_left hx, max_eq_right hy,
      max_eq_right (neg_nonpos.mpr hx), max_eq_left (neg_nonneg.mpr hy),
      sub_zero, zero_sub, neg_neg, max_eq_left hx, max_eq_right hy, sub_neg_eq_add]
    rcases le_total 0 (x+y) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, max_eq_right hx, max_eq_left hy,
      max_eq_left (neg_nonneg.mpr hx), max_eq_right (neg_nonpos.mpr hy),
      zero_sub, sub_zero, max_eq_right (neg_nonpos.mpr hy), max_eq_left (neg_nonneg.mpr hx)]
    rcases le_total 0 (x+y) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith : -x-y ≤ 0)]; ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith : 0 ≤ -x-y)]; ring
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy),
      max_eq_right hx, max_eq_right hy, max_eq_left (neg_nonneg.mpr hx),
      max_eq_left (neg_nonneg.mpr hy)]
    simp
    ring

theorem distance (x y : ℝ) :
    |x-y| - abs (|x| - |y|) = 2 * GreenJoin.fee x y := by
  unfold GreenJoin.fee
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
    ring
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx)),
      sub_neg_eq_add]
    ring
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (sub_nonpos.mpr (hx.trans hy)),
      show -x-y = -(x+y) by ring, abs_neg]
    ring
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy),
      show -x - -y = -(x-y) by ring, abs_neg]
    ring

def reversal (t u : ℝ) := GreenJoin.fee (exactTraceReading u) (rho t * exactTraceReading (u-t))

private theorem step (t u : ℝ) :
    fresh plus t u + fresh minus t u = fresh mag t u + reversal t u := by
  have e := pointwise (g u) (rho t * g (u-t))
  have scale (v : ℝ) : max (rho t * v) 0 = rho t * max v 0 := by
    rw [mul_max_of_nonneg _ _ (rho_pos t).le, mul_zero]
  rw [abs_mul, abs_of_pos (rho_pos t), ← mul_neg, scale, scale] at e
  exact e

theorem identity {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) :
    I exactTraceReading a b t + I (fun u => -exactTraceReading u) a b t =
      Iabs a b t + ∫ u in min (a+t) b..b, reversal t u := by
  rcases le_total b (a+t) with hs | hl
  · rw [Iabs, short _ hs, short _ hs, short _ hs, min_eq_right hs]
    simp only [abs_max_zero, integral_same, add_zero]
    exact (int_split ha hab).symm
  have hp := int_fresh ha ht hl (f := plus) (fun h k => (parts h k).1)
  have hn := int_fresh ha ht hl (f := minus) (fun h k => (parts h k).2)
  have hm := int_fresh ha ht hl (f := mag) (fun h k => (int_g h k).abs)
  have hr : IntervalIntegrable (reversal t) volume (a+t) b := by
    have he : reversal t = fun u => (fresh plus t u + fresh minus t u) - fresh mag t u := by
      funext u
      rw [step, add_sub_cancel_left]
    rw [he]
    exact (hp.add hn).sub hm
  have he : (∫ u in a+t..b, fresh plus t u) + (∫ u in a+t..b, fresh minus t u) =
      (∫ u in a+t..b, fresh mag t u) + ∫ u in a+t..b, reversal t u := by
    rw [← integral_add hp hn, ← integral_add hm hr]
    simp_rw [step]
  simp only [Iabs, I, min_eq_left hl, abs_max_zero]
  rw [add_add_add_comm, add_assoc (∫ u in a..a+t, |exactTraceReading u|)]
  exact congrArg₂ (· + ·) (int_split ha (by linarith : a ≤ a+t)).symm he

#print axioms pointwise
#print axioms distance
#print axioms identity
end
end GreenFoldReversal
