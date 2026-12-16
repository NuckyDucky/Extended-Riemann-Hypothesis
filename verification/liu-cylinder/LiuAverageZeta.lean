import LiuAverageRectangle
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The logarithmic derivative for the unpainted factorial sequence,
using the pole and Dirichlet series in Mathlib. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Topology Real Metric
open ArithmeticFunction hiding log
open Complex hiding exp log

def rational (m : ℕ) : ℝ := vonMangoldt m / m

theorem rational_nonneg (m : ℕ) : 0 ≤ rational m :=
  div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)

theorem rational_term (m : ℕ) (z : ℂ) :
    summand rational z m =
      LSeries.term (fun k => (vonMangoldt k : ℂ)) (1+z) m := by
  by_cases hm : m = 0
  · simp [hm,summand,rational]
  have h0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  rw [summand,rational,LSeries.term_of_ne_zero hm,ofReal_div,
    Complex.ofReal_log (Nat.cast_nonneg _), ofReal_natCast, Complex.cpow_add _ _ h0,
    Complex.cpow_one,Complex.cpow_def_of_ne_zero h0,neg_mul,mul_comm z,Complex.exp_neg]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem rational_summable {a : ℝ} (ha : 0 < a) : Summable (lineMass rational a) := by
  have hs : 1 < (1+point a 0).re := by simp [point,ha]
  have h := LSeriesSummable_vonMangoldt hs
  unfold LSeriesSummable at h
  simpa only [← rational_term,norm_summand] using h.norm

def poleRemoved : ℂ → ℂ :=
  Function.update (fun s => (s-1)*riemannZeta s) 1 1

theorem away_eq {s : ℂ} (hs : s ≠ 1) :
    poleRemoved =ᶠ[𝓝 s] (fun w => (w-1)*riemannZeta w) := by
  filter_upwards [isOpen_ne.mem_nhds hs] with w hw
  exact Function.update_of_ne hw _ _

theorem entire_removed : Differentiable ℂ poleRemoved := by
  have h (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ poleRemoved s :=
    (DifferentiableAt.mul (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z-1) s)
      (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq (away_eq hs)
  intro s
  by_cases hs : s = 1
  · subst s
    apply AnalyticAt.differentiableAt
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact h w hw
    · exact continuousAt_update_same.mpr riemannZeta_residue_one
  exact h s hs

theorem deriv_removed {s : ℂ} (hs : s ≠ 1) :
    deriv poleRemoved s = riemannZeta s + (s-1)*deriv riemannZeta s := by
  rw [(away_eq hs).deriv_eq,deriv_fun_mul (by fun_prop)
    (differentiableAt_riemannZeta hs),deriv_sub_const,deriv_id'',one_mul]

theorem rational_regular {z : ℂ} (hz : 0 < z.re) :
    regular rational z = -deriv poleRemoved (1+z) / poleRemoved (1+z) := by
  have hs : 1 < (1+z).re := by simp [hz]
  have hs' : 1+z ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have h0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hζ := riemannZeta_ne_zero_of_one_lt_re hs
  have h : series rational z = LSeries (fun n => (vonMangoldt n:ℂ)) (1+z) := by
    simp only [series, LSeries, rational_term]
  rw [regular, h, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    deriv_removed hs',poleRemoved, Function.update_of_ne hs',add_sub_cancel_left]
  field_simp
  ring

theorem rational_extends {r a H : ℝ} (ha : 0 < a)
    (h : ∀ z ∈ rectangle r a H, poleRemoved (1+z) ≠ 0) :
    extendsOn rational r a H := by
  refine ⟨fun z => -deriv poleRemoved (1+z)/poleRemoved (1+z), ?_,?_⟩
  · have hd : Differentiable ℂ (fun z : ℂ => 1+z) := by fun_prop
    exact ((entire_removed.deriv.comp hd).neg.differentiableOn).div
      (entire_removed.comp hd).differentiableOn h
  · intro t _
    exact (rational_regular (by simp [point,ha])).symm

/-- A positive fixed displacement follows from the pole alone. -/
theorem rational_local :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ a, 0 < a → a ≤ r → extendsOn rational r a r := by
  have he : poleRemoved 1 ≠ 0 := by simp [poleRemoved]
  have hn := (entire_removed 1).continuousAt.eventually_ne he
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp hn
  let r := min 1 (d/4)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  refine ⟨r, hr, min_le_left _ _, ?_⟩
  intro a ha har
  apply rational_extends ha
  intro z hz
  apply hb
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
  have hx : |z.re| ≤ r := abs_le.mpr ⟨hz.1.1,hz.1.2.trans har⟩
  have hy : |z.im| ≤ r := abs_le.mpr hz.2
  have hh : r ≤ d/4 := min_le_right _ _
  exact (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith)

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.rational_summable
#print axioms FieldTarget.LiuAverage.rational_local
