import LiuIntegralRow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
A primitive on logarithmic height for the compact prime tent. The positive
part is squared before taking differences, so the identity also holds
at the bends. Only evaluations at the two endpoints are required.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Cell
open Real Filter Topology MeasureTheory

def sqPlus (x : ℝ) := max 0 x ^ 2

theorem dsqPlus (x : ℝ) : HasDerivAt sqPlus (2*max 0 x) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_left h.le, mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with t ht
    change max 0 t ^ 2 = 0
    rw [max_eq_left (show t ≤ 0 from le_of_lt ht)]
    norm_num
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero, max_self, mul_zero]
    have ht : Tendsto (fun t : ℝ => max 0 t) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => max 0 t) := continuous_const.max continuous_id
      have ht' : ContinuousWithinAt (fun t : ℝ => max 0 t) {0}ᶜ 0 := hc.continuousWithinAt
      simpa using ht'.tendsto
    refine ht.congr' (Eventually.of_forall fun t => ?_)
    simp only [zero_add,sqPlus,max_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,smul_eq_mul]
    rcases le_or_gt t 0 with h|h
    · simp [max_eq_left h]
    · rw [max_eq_right h.le]
      field_simp
  · rw [max_eq_right h.le]
    have dh : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      simpa using! (hasDerivAt_id' x).pow 2
    refine dh.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with t ht
    exact congrArg (fun u : ℝ => u^2) (max_eq_right (show 0 ≤ t from le_of_lt ht))

def gate (a b t : ℝ) := 2 * sqPlus (a * exp (t/2) - b) / exp (t/2)

private theorem gate_formula {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) :
    (2*(2*max 0 (a*x-b) * (a*(x*(1/2))))*x -
      2*sqPlus (a*x-b)*(x*(1/2))) / x^2 = max 0 (a^2*x^2-b^2)/x := by
  unfold sqPlus
  rcases le_total (a*x) b with h|h
  · have hh := pow_le_pow_left₀ (mul_nonneg ha hx.le) h 2
    rw [mul_pow] at hh
    simp [max_eq_left (sub_nonpos.mpr h),max_eq_left (sub_nonpos.mpr hh)]
  · have hh := pow_le_pow_left₀ hb h 2
    rw [mul_pow] at hh
    rw [max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr hh)]
    field_simp
    ring

theorem dgate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    HasDerivAt (gate a b) (max 0 (a^2 * exp t - b^2) / exp (t/2)) t := by
  have he := ((hasDerivAt_id' t).div_const 2).exp
  have hd := (he.const_mul a).sub_const b
  have hp := (dsqPlus (a*exp (t/2)-b)).comp t hd
  have hn := (hp.const_mul 2).div he (exp_pos _).ne'
  have hh : exp (t/2)^2 = exp t := by
    rw [sq,← Real.exp_add,add_halves]
  rw [← hh, ← gate_formula ha hb (exp_pos (t/2))]
  exact hn

def primitive (r p t : ℝ) :=
  gate (√(r/p)) 1 t - (1+r)*gate (√(1/p)) 1 t + gate (√(1/p)) (√r) t

theorem dprimitive {r p : ℝ} (hr : 0 < r) (h1 : r ≤ 1) (hp : 0 < p) (t : ℝ) :
    HasDerivAt (primitive r p) (tent r (exp t / p) / exp (t/2)) t := by
  have a := dgate (Real.sqrt_nonneg (r/p)) zero_le_one t
  have b := dgate (Real.sqrt_nonneg (1/p)) zero_le_one t
  have c := dgate (Real.sqrt_nonneg (1/p)) (Real.sqrt_nonneg r) t
  have hh := (a.sub (b.const_mul (1+r))).add c
  rw [Real.sq_sqrt (div_pos hr hp).le,Real.sq_sqrt (div_pos one_pos hp).le,
    Real.sq_sqrt hr.le,one_pow,show r/p*exp t = r*(exp t/p) by ring,
    show 1/p * exp t = exp t / p by ring] at hh
  rw [Pair.tent_of_depth hr h1,add_div,sub_div,mul_div_assoc]
  exact hh

theorem cell_integral {r p : ℝ} (hr : 0 < r) (h1 : r ≤ 1) (hp : 0 < p) (u v : ℝ) :
    (∫ t in u..v, tent r (exp t/p) / exp (t/2)) =
       primitive r p v - primitive r p u := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => dprimitive hr h1 hp t) ?_
  apply Continuous.intervalIntegrable
  have ht : Continuous (fun t : ℝ => tent r (exp t/p)) := by
    unfold tent
    fun_prop
  have he : Continuous (fun t : ℝ => exp (t/2)) := by fun_prop
  exact ht.div he fun _ => (exp_pos _).ne'

#print axioms dsqPlus
#print axioms dgate
#print axioms dprimitive
#print axioms cell_integral
end FieldTarget.CylinderThesis.TurnPulse.Cell
