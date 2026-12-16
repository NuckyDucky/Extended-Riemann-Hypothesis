import LiuAverageTransform

/-! A vertical integral for nonnegative coefficients, including the extra
1/n in the coefficients themselves. A finite sub-sum only uses positivity. -/
noncomputable section
namespace FieldTarget.LiuAverage
open MeasureTheory Real LiuPrime
open Complex hiding exp log

def summand (c : ℕ → ℝ) (z : ℂ) (m : ℕ) : ℂ :=
  c m * Complex.exp (-z * log m)

def series (c : ℕ → ℝ) (z : ℂ) : ℂ := ∑' m, summand c z m

def lineMass (c : ℕ → ℝ) (a : ℝ) (m : ℕ) := |c m| * exp (-a * log m)

def regular (c : ℕ → ℝ) (z : ℂ) := series c z - z⁻¹

theorem norm_summand (c : ℕ → ℝ) (a t : ℝ) (m : ℕ) :
    ‖summand c (point a t) m‖ = lineMass c a m := by
  simp only [summand, lineMass, point, _root_.norm_mul, Complex.norm_exp, norm_real,
    Real.norm_eq_abs, mul_re,mul_im,neg_re,neg_im, ofReal_re,ofReal_im,add_im,add_re,
    I_re,I_im,zero_mul,mul_zero,sub_zero,add_zero]

theorem series_cont {c : ℕ → ℝ} {a : ℝ} (hc : Summable (lineMass c a)) :
    Continuous fun t => series c (point a t) := by
  exact continuous_tsum (f:=fun m t => summand c (point a t) m)
    (fun m => by unfold summand point; fun_prop) hc (fun m t => (norm_summand c a t m).le)

theorem norm_series {c : ℕ → ℝ} {a : ℝ} (hc : Summable (lineMass c a)) (t : ℝ) :
    ‖series c (point a t)‖ ≤ ∑' m, lineMass c a m := by
  have hs : Summable (fun m => ‖summand c (point a t) m‖) := by
    simpa only [norm_summand] using hc
  simpa only [series,norm_summand] using norm_tsum_le_tsum_norm hs

theorem int_series (u : ℝ) {v : ℝ} (hv : 0 < v) {c : ℕ → ℝ}
    {a : ℝ} (hc : Summable (lineMass c a)) :
    Integrable fun t => W u v (point a t) * series c (point a t) := by
  apply ((W_integrable u a hv).norm.mul_const (∑' m, lineMass c a m)).mono'
  · exact ((show Continuous (fun t => W u v (point a t)) by unfold W point; fun_prop).mul
      (series_cont hc)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_series hc t) (norm_nonneg _)

theorem vert_series (u : ℝ) {v : ℝ} (hv : 0 < v) {c : ℕ → ℝ}
    {a : ℝ} (hc : Summable (lineMass c a)) :
    HasSum (fun m : ℕ => 2*π*(c m * gaussian v (log m - u)))
      (vert (series c) u v a).re := by
  let f (m : ℕ) (t : ℝ) := W u v (point a t) * summand c (point a t) m
  have he (m : ℕ) (t : ℝ) : f m t = (c m:ℂ) * W (u-log m) v (point a t) := by
    unfold f summand
    rw [mul_left_comm, W_shift]
  have hI (m : ℕ) : Integrable (f m) := by
    simp_rw [show f m = fun t => c m * W (u-log m) v (point a t) from funext (he m)]
    exact (W_integrable _ a hv).const_mul _
  have hsum : Summable (fun m => ∫ t : ℝ, ‖f m t‖) := by
    simp only [f, norm_mul,norm_summand,integral_mul_const]
    exact hc.mul_left _
  have h := hasSum_integral_of_summable_integral_norm hI hsum
  have hleft (m : ℕ) : (∫ t : ℝ, f m t) =
      ((2*π*(c m * gaussian v (log m-u)) : ℝ) : ℂ) := by
    simp_rw [he,integral_const_mul,W_integral _ _ hv]
    rw [gaussian,gaussian, show (u-log m)^2 = (log m-u)^2 by ring]
    push_cast
    ring
  have hright (t : ℝ) : (∑' m, f m t) = W u v (point a t)*series c (point a t) := by
    rw [series,← tsum_mul_left]
  simp only [hleft,hright] at h
  simpa only [reCLM_apply, ofReal_re,vert] using Complex.reCLM.hasSum h

theorem vert_regular (u : ℝ) {v : ℝ} (hv : 0 < v) {c : ℕ → ℝ}
    {a : ℝ} (ha : 0 < a) (hc : Summable (lineMass c a)) :
    (vert (series c) u v a).re ≤ 2*π + ‖vert (regular c) u v a‖ := by
  obtain ⟨hp,hp'⟩ := pole_integral u ha hv
  have he : vert (regular c) u v a =
      vert (series c) u v a - vert (fun z => z⁻¹) u v a := by
    simp only [vert,regular,mul_sub,integral_sub (int_series u hv hc) hp]
  have hh := re_le_norm (vert (regular c) u v a)
  rw [he,sub_re] at hh
  rw [he]
  linarith only [hh, hp']

theorem finite_upper (u : ℝ) {v : ℝ} (hv : 0 < v) {c : ℕ → ℝ}
    (hpos : ∀ m, 0 ≤ c m) {a : ℝ} (ha : 0 < a) (hc : Summable (lineMass c a))
    (P : Finset ℕ) :
    2*π*(∑ m ∈ P, c m * gaussian v (log m-u)) ≤ 2*π + ‖vert (regular c) u v a‖ := by
  rw [Finset.mul_sum]
  apply le_trans _ (vert_regular u hv ha hc)
  have hs := vert_series u hv hc
  rw [← hs.tsum_eq]
  apply hs.summable.sum_le_tsum
  intro m _
  have := hpos m
  unfold gaussian
  positivity

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.finite_upper
