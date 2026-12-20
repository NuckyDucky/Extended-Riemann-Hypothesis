import LiuRamp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp

/-!
The smooth dilated weight decomposes as positive averages of the same
piecewise linear ramps that define the compact cylinder tent.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Smooth
open Set Filter Real MeasureTheory intervalIntegral
open Scott.Endpoint (F)

theorem cont_density : Continuous density := by
  have h : density = fun u : ℝ => if u ≤ 1 then 6-8*u+3*u^2 else 1/(max 1 u)^2 := by
    funext u
    unfold density
    split
    · rfl
    · rw [max_eq_right (by linarith)]
  rw [h]
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · have hpos (x : ℝ) : (max 1 x)^2 ≠ 0 :=
      pow_ne_zero 2 (zero_lt_one.trans_le (le_max_left _ _)).ne'
    have hden : Continuous (fun x : ℝ => (max 1 x)^2) := by fun_prop
    exact (show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const).div hden hpos
  · intro x hx
    change x = 1 at hx
    rw [hx]
    norm_num

def part (y u : ℝ) := density u * (1-u/y)
def sectionAt (y u : ℝ) := density u * max 0 (1-u/y)

theorem cont_part (y : ℝ) : Continuous (part y) :=
  cont_density.mul (continuous_const.sub (continuous_id.div_const _))
theorem cont_section (y : ℝ) : Continuous (sectionAt y) :=
  cont_density.mul (continuous_const.max (continuous_const.sub (continuous_id.div_const _)))

private def ant (y x : ℝ) :=
  (6*x-4*x^2+x^3) - (3*x^2-8/3*x^3+3/4*x^4)/y
private def ant' (y x : ℝ) :=
  (4-1/x) - (log x+13/12)/y

private theorem below (y x : ℝ) (hx : x ≤ 1) :
    HasDerivAt (ant y) (part y x) x := by
  have d := hasDerivAt_id' x
  have d₁ := (((d.const_mul 6).sub ((d.pow 2).const_mul 4)).add (d.pow 3))
  have d₂ := ((((d.pow 2).const_mul 3).sub ((d.pow 3).const_mul (8/3))).add
    ((d.pow 4).const_mul (3/4)))
  convert d₁.sub (d₂.div_const y) using 1
  all_goals try rfl
  simp only [part,density,ite_eq_left hx]
  ring

private theorem above (y x : ℝ) (hx : 1 < x) :
    HasDerivAt (ant' y) (part y x) x := by
  have hn : x ≠ 0 := by linarith
  have d₁ := ((hasDerivAt_const x (4:ℝ)).sub
    ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hn))
  have d₂ := ((Real.hasDerivAt_log hn).add_const (13/12)).div_const y
  convert d₁.sub d₂ using 1
  all_goals try rfl
  simp only [part,density,ite_eq_right (not_le.mpr hx)]
  by_cases hy : y = 0
  · simp [hy,neg_div]
  field_simp
  ring

private theorem low_mass (y : ℝ) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    (∫ u in (0:ℝ)..z, part y u) = ant y z := by
  have e := integral_eq_sub_of_hasDerivAt (f:=ant y)
    (fun x h => below y x (le_trans (show x ≤ z by
      rw [uIcc_of_le hz.le] at h; exact h.2) hz')) ((cont_part y).intervalIntegrable 0 z)
  rw [e]
  simp [ant]

theorem direct (y : ℝ) (hy : 0 < y) :
    (∫ u in (0:ℝ)..y, part y u) = F y := by
  rw [liu_weight hy]
  rcases le_or_gt y 1 with h|h
  · rw [low_mass _ hy h]
    simp [ant,mass,moment,h]
  have hc : ContinuousOn (ant' y) (Icc 1 y) := by
    have hn : ∀ z ∈ Icc 1 y, z ≠ 0 := fun z hz => (zero_lt_one.trans_le hz.1).ne'
    exact (continuousOn_const.sub (continuousOn_const.div continuousOn_id hn)).sub
      (((continuousOn_id.log hn).add continuousOn_const).div_const _)
  have e := integral_eq_sub_of_hasDerivAt_of_le h.le hc (fun x hx => above y x hx.1)
    ((cont_part y).intervalIntegrable 1 y)
  rw [← integral_add_adjacent_intervals ((cont_part y).intervalIntegrable 0 1)
    ((cont_part y).intervalIntegrable 1 y),low_mass _ zero_lt_one le_rfl,e]
  simp only [ant,ant',mass,moment,ite_eq_right (not_le.mpr h),log_one]
  ring

theorem mixture {y R : ℝ} (hy : 0 < y) (hR : y ≤ R) :
    (∫ u in (0:ℝ)..R, sectionAt y u) = F y := by
  have low : (∫ u in (0:ℝ)..y, sectionAt y u) = ∫ u in (0:ℝ)..y, part y u := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le hy.le] at hx
    simp only [sectionAt,part,max_eq_right (sub_nonneg.mpr ((div_le_one hy).mpr hx.2))]
  have high : (∫ u in y..R, sectionAt y u) = ∫ _ in y..R, (0:ℝ) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le hR] at hx
    simp only [sectionAt,max_eq_left (sub_nonpos.mpr ((one_le_div hy).mpr hx.1)),mul_zero]
  rw [← integral_add_adjacent_intervals ((cont_section y).intervalIntegrable 0 y)
    ((cont_section y).intervalIntegrable y R),low,high,direct y hy]
  simp

#print axioms cont_density
#print axioms direct
#print axioms mixture
end FieldTarget.CylinderThesis.TurnPulse.Smooth
