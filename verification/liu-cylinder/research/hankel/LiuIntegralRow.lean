import LiuPositive

/-!
The same integral at an arbitrary common finite cutoff. Scaling by
1/X cancels the 1/p in the smooth prime sum. Nothing about the
distribution of the support or the sign of the weights is assumed.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Smooth
open Set Real MeasureTheory
open Scott.Endpoint (F)

def smoothRow (S : Finset ℕ) (w : ℕ → ℝ) (X : ℝ) :=
  ∑ p ∈ S, w p / p * F (X/p)
def compactRow (S : Finset ℕ) (w : ℕ → ℝ) (r X : ℝ) :=
  ∑ p ∈ S, w p * tent r (X/p)

theorem reflect_row (S : Finset ℕ) (w : ℕ → ℝ) (hs : ∀ p ∈ S, 0 < p)
    (r u : ℝ) {X : ℝ} (hr : 0 < r) (hx : 0 < X) (hu : 0 ≤ u) :
    density u * (u/X) * compactRow S w r (X/u) =
      ∑ p ∈ S, w p / p * (density u * tent r (u/(X/p))) := by
  unfold compactRow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h : 0 < (p:ℝ) := by exact_mod_cast hs p hp
  rcases hu.eq_or_lt with hu|hu
  · subst u
    have hz : tent r 0 = 0 := by
      unfold tent
      apply max_eq_left
      exact min_le_of_left_le (sub_nonpos.mpr hr.le)
    simp [hz]
  · have hflip := reflected_tent r (div_pos hx h) hu
    have hY : X / u / p = X / p / u := by ring
    rw [hflip,hY]
    field_simp

theorem integral_row (S : Finset ℕ) (w : ℕ → ℝ) (hs : ∀ p ∈ S, 0 < p)
    {r X : ℝ} (hr : 0 < r) (hl : r ≤ 1) (hx : 0 < X) :
    (∫ u in (0:ℝ)..(X/r), density u * (u/X) * compactRow S w r (X/u)) =
      smoothRow S w (X/r) - (1+r)*smoothRow S w X + r*smoothRow S w (r*X) := by
  have h : ∀ p ∈ S, IntervalIntegrable
      (fun u : ℝ => w p / p * (density u * tent r (u/(X/p)))) volume 0 (X/r) := by
    intro p _
    apply Continuous.intervalIntegrable
    unfold tent
    have hd := cont_density
    fun_prop
  have e : (∫ u in (0:ℝ)..(X/r), density u * (u/X) * compactRow S w r (X/u)) =
      ∫ u in (0:ℝ)..(X/r), ∑ p ∈ S, w p / p * (density u * tent r (u/(X/p))) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (div_pos hx hr).le] at hu
    exact reflect_row S w hs r u hr hx hu.1
  rw [e, intervalIntegral.integral_finsetSum h]
  unfold smoothRow
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p from hs p hp)
  have hp₀ := zero_lt_one.trans_le hp'
  have hR := div_le_div_of_nonneg_right (div_le_self hx.le hp') hr.le
  rw [intervalIntegral.integral_const_mul,positive_bridge hr hl (div_pos hx hp₀) hR,
    show X / p / r = X / r / p by ring, mul_div_assoc r X]
  ring

#print axioms reflect_row
#print axioms integral_row
end FieldTarget.CylinderThesis.TurnPulse.Smooth
