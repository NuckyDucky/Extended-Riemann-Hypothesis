import HelixActive
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Orders of vanishing of the continued counting formulas.
We work away from the pole. No assertion about zero locations is assumed. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census

def shift (s : ℂ) : ℂ := 1/(3:ℂ)^s

theorem shift_ne (s : ℂ) : shift s ≠ 0 := by
  exact div_ne_zero one_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))

theorem shift_analytic (s : ℂ) : AnalyticAt ℂ shift s := by
  have ha : AnalyticAt ℂ (fun z : ℂ => (3:ℂ)^z) s := by
    simp only [Complex.cpow_def_of_ne_zero (by norm_num : (3:ℂ) ≠ 0)]
    exact (analyticAt_const.mul analyticAt_id).cexp'
  exact analyticAt_const.div ha (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))

theorem shift_small {s : ℂ} (hs : 0 < s.re) : ‖shift s‖ < 1 := by
  have h : 1 < ‖(3:ℂ)^s‖ := by
    have he := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : 0 < (3:ℝ)) s
    push_cast at he
    rw [he]
    exact Real.one_lt_rpow (by norm_num) hs
  rw [shift,norm_div,norm_one,div_lt_iff₀ (zero_lt_one.trans h),one_mul]
  exact h

theorem active_factor_ne {s : ℂ} (hs : 0 < s.re) : 1 - shift s ≠ 0 := by
  intro he
  have h := shift_small hs
  rw [← sub_eq_zero.mp he,norm_one] at h
  exact lt_irrefl _ h

private theorem order_prod (f : ℂ → ℂ) {s : ℂ} (hs : s ≠ 1) (hf : AnalyticAt ℂ f s)
    (hn : f s ≠ 0) (n : ℕ) :
    analyticOrderAt (f * riemannZeta ^ n) s = n • analyticOrderAt riemannZeta s := by
  have hz := analyticOn_riemannZeta s hs
  rw [analyticOrderAt_mul hf (hz.pow n),hf.analyticOrderAt_eq_zero.mpr hn,
    zero_add,analyticOrderAt_pow hz]

theorem silent_order (d : ℕ) {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt (silentFormula d) s = (d+1) • analyticOrderAt riemannZeta s := by
  exact order_prod shift hs (shift_analytic s) (shift_ne s) (d+1)

theorem active_order (d : ℕ) {s : ℂ} (hs : s ≠ 1) (hp : 0 < s.re) :
    analyticOrderAt (activeFormula d) s = (d+2) • analyticOrderAt riemannZeta s := by
  exact order_prod (fun z => 1 - shift z) hs (analyticAt_const.sub (shift_analytic s))
    (active_factor_ne hp) (d+2)

theorem full_order (d : ℕ) {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s = 0) :
    analyticOrderAt (seriesFormula d) s = (d+1) • analyticOrderAt riemannZeta s := by
  have ha := analyticOn_riemannZeta s hs
  have hb := shift_analytic s
  refine order_prod colorFactor hs ((ha.sub (hb.mul ha)).add hb) ?_ (d+1)
  simpa only [shift,colorFactor,hz,mul_zero,sub_zero,zero_add] using shift_ne s

theorem silent_zero (d : ℕ) (s : ℂ) :
    silentFormula d s = 0 ↔ riemannZeta s = 0 := by
  change shift s * riemannZeta s ^ (d+1) = 0 ↔ _
  simp [shift_ne]

theorem active_zero (d : ℕ) {s : ℂ} (hs : 0 < s.re) :
    activeFormula d s = 0 ↔ riemannZeta s = 0 := by
  change (1-shift s) * riemannZeta s ^ (d+2) = 0 ↔ _
  simp [active_factor_ne hs]

#print axioms silent_order
#print axioms active_order
#print axioms full_order
#print axioms silent_zero
#print axioms active_zero
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
