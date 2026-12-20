import LiuSlice
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
At a prime where the formula changes branch, the exact difference
after multiplication by the argument is a fifth power divided by
five times an intermediate point.
-/
noncomputable section
namespace Scott.Endpoint.Slice
open Real Set

def gap (y : ℝ) := (3*y^2 - (4/3)*y^3 + (1/4)*y^4 - 4*y) + log y + 25/12

theorem gap_eq {y : ℝ} (hy : 0 < y) : gap y = y * (low y - high y) := by
  unfold gap low high
  field_simp
  ring

theorem gap_one : gap 1 = 0 := by norm_num [gap]

theorem gap_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt gap ((y-1)^4/y) y := by
  have h := hasDerivAt_id' y
  have ha := (h.pow 2).const_mul 3
  have hb := (h.pow 3).const_mul (4/3)
  have hc := (h.pow 4).const_mul (1/4)
  have hd := h.const_mul 4
  have he := ((((ha.sub hb).add hc).sub hd).add (hasDerivAt_log hy.ne')).add_const (25/12)
  convert he using 1
  · rfl
  · norm_num
    field_simp
    ring

theorem fifth_deriv (y : ℝ) :
    HasDerivAt (fun t : ℝ => (t-1)^5) (5*(y-1)^4) y := by
  simpa using! ((hasDerivAt_id' y).sub_const 1).pow 5

theorem gap_ratio {a b : ℝ} (ha : 0 < a) (hab : a < b) (h : a = 1 ∨ b = 1) :
    ∃ c ∈ Ioo a b, 5*c*(gap b - gap a) = (b-1)^5-(a-1)^5 := by
  obtain ⟨c,hc,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope gap (fun t => (t-1)^4/t) hab
    (fun _ ht => (gap_deriv (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun _ ht => gap_deriv (ha.trans ht.1)) (fun t => (t-1)^5) (fun t => 5*(t-1)^4)
    (fun t _ => (fifth_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => fifth_deriv t)
  have hp := ha.trans hc.1
  have hn : c-1 ≠ 0 := by
    rcases h with rfl|rfl <;> rcases hc with ⟨hl,hr⟩ <;> linarith
  refine ⟨c,hc,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 4 hn)
  rw [← mul_div_assoc,div_eq_iff hp.ne'] at e
  linarith only [e]

theorem gap_fifth {y : ℝ} (hy : 0 < y) :
    ∃ c ∈ Icc (min 1 y) (max 1 y), 5*c*y*(low y - high y) = (y-1)^5 := by
  have hg (t : ℝ) : 5*t*y*(low y - high y) = 5*t*gap y := by rw [gap_eq hy]; ring
  simp_rw [hg]
  rcases lt_trichotomy y 1 with hl|he|hr
  · obtain ⟨c,hc,eq⟩ := gap_ratio hy hl (Or.inr rfl)
    rw [min_eq_right hl.le,max_eq_left hl.le]
    refine ⟨c,Ioo_subset_Icc_self hc,?_⟩
    rw [gap_one] at eq
    linarith only [eq]
  · subst y
    exact ⟨1,by simp,by simp [gap_one]⟩
  · obtain ⟨c,hc,eq⟩ := gap_ratio zero_lt_one hr (Or.inl rfl)
    rw [min_eq_left hr.le,max_eq_right hr.le]
    refine ⟨c,Ioo_subset_Icc_self hc,?_⟩
    rw [gap_one] at eq
    linarith only [eq]

theorem gap_near {y : ℝ} (hy : 1/2 ≤ y) :
    |low y - high y| ≤ 4/5*|y-1|^5 := by
  obtain ⟨c,hc,e⟩ := gap_fifth (show 0 < y by linarith)
  have h : 1/2 ≤ c := (le_min (by norm_num) hy).trans hc.1
  have hp : 0 < 5*c*y := by
    have hc' : 0 < c := by linarith
    have hy' : 0 < y := by linarith
    positivity
  have aux := congrArg abs e
  rw [abs_mul,abs_of_pos hp,abs_pow] at aux
  have hcy : 1/2 * (1/2) ≤ c*y := mul_le_mul h hy (by norm_num) (by linarith)
  linarith only [aux,mul_le_mul_of_nonneg_right hcy (abs_nonneg (low y-high y))]

#print axioms gap_eq
#print axioms gap_deriv
#print axioms gap_ratio
#print axioms gap_fifth
#print axioms gap_near
end Scott.Endpoint.Slice
