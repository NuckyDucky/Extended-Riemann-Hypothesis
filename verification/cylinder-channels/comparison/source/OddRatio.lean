import OddDottieProduct
import OddIntegerTail

/-!
# From the fifth level on the product approaches d from above
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds QuartetRadius Real
noncomputable section

private theorem large_x {n : ℕ} (hn : 4 ≤ n) : 12 < x (levelHeight n) := by
  apply lt_of_lt_of_le _ (level_coordinates n).2.1
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  unfold position
  nlinarith [pi_gt_three]

theorem large_height {n : ℕ} (hn : 4 ≤ n) : 3 < levelHeight n := by
  by_contra! hf
  let t := levelHeight n
  have he : exp t ≤ 21 := by
    apply (exp_le_exp.mpr hf).trans
    have h : exp 3 = exp 1^3 := by rw [← exp_nat_mul]; norm_num
    rw [h]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 3).trans (by norm_num)
  have hneg : exp (-t) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (levelHeight_spec n).1.le)
  have hx : x t ≤ cosh t := by
    exact mul_le_of_le_one_right (cosh_pos _).le (sin_le_one _)
  rw [Real.cosh_eq] at hx
  have h : 12 < x t := large_x hn
  linarith

private theorem angle_linear {n : ℕ} (hn : 4 ≤ n) :
    0 ≤ endpoint n - x (levelHeight n) ∧
    (endpoint n - x (levelHeight n))*x (levelHeight n) < 6/5 * levelHeight n := by
  let t := levelHeight n
  obtain ⟨ht,hl⟩ := levelHeight_spec n
  change 2*(θ t+x t)-π = _ at hl
  have hd : endpoint n - x t = θ t-π/2 := by unfold endpoint; linarith
  have hs : 0 < sinh t := sinh_pos_iff.mpr ht
  have ha : 0 < a t := div_pos ht hs
  have hb : a t < 1 := (div_lt_one hs).mpr (self_lt_sinh_iff.mpr ht)
  have hθ : 0 ≤ θ t-π/2 := sub_nonneg.mpr (pi_div_two_le_arccos.mpr (by linarith))
  have hu : θ t-π/2 < π/2 := by
    have h : θ t < π := arccos_lt_pi.mpr (by linarith)
    linarith
  have hcos : 0 < cos (θ t-π/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hu⟩
  have h := mul_le_mul_of_nonneg_right (le_tan hθ hu) hcos.le
  rw [tan_mul_cos hcos.ne',cos_sub_pi_div_two,sin_sub_pi_div_two,
    show cos (θ t) = -a t from cos_arccos (by linarith) (by linarith),neg_neg] at h
  have ht3 : 3 < t := large_height hn
  have h4 : 4 < exp t := by linarith [Real.add_one_le_exp t]
  have hr : cosh t < 6/5 * sinh t := by
    rw [cosh_eq,sinh_eq,exp_neg]
    have hm : 11*(exp t)⁻¹ < exp t := by
      rw [← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
      nlinarith
    linarith
  rw [hd]
  refine ⟨hθ, ?_⟩
  calc
    _ = cosh t * ((θ t-π/2)*sin (θ t)) := by change _ * (cosh t * sin (θ t)) = _; ring
    _ ≤ cosh t * a t := mul_le_mul_of_nonneg_left h (cosh_pos _).le
    _ < (6/5*sinh t) * a t := mul_lt_mul_of_pos_right hr ha
    _ = 6/5*t := by rw [a]; field_simp

theorem radius_gt {n : ℕ} (hn : 4 ≤ n) :
    (endpoint n)^2 < (x (levelHeight n))^2 + (levelHeight n)^2 := by
  obtain ⟨hl,hu⟩ := angle_linear hn
  have ht := large_height hn
  have hx := large_x hn
  have hs : endpoint n - x (levelHeight n) ≤ 2 := by
    have h := (level_coordinates n).2.1
    unfold endpoint
    unfold position at h
    linarith [pi_lt_four]
  have hr : 6*(endpoint n - x (levelHeight n))^2 ≤
      (endpoint n - x (levelHeight n))*x (levelHeight n) := by
    nlinarith only [mul_le_mul_of_nonneg_left (show
      6*(endpoint n-x (levelHeight n)) ≤ x (levelHeight n) by linarith) hl]
  nlinarith only [hu,hr,ht,sq_nonneg (levelHeight n-3)]

theorem ratio_log {n : ℕ} (hn : 4 ≤ n) :
    0 < -log (dottieFactor n) ∧
    -log (dottieFactor n) ≤ logHeight (n+1)^2 / (π^2 * ((n:ℝ)+1)^2) := by
  have hx := large_x hn
  have ht := (levelHeight_spec n).1
  have he : 0 < endpoint n := by unfold endpoint; positivity
  constructor
  · exact neg_pos.mpr (log_neg (dottieFactor_pos n) ((div_lt_one (by positivity)).mpr (radius_gt hn)))
  rw [← log_inv,dottieFactor,inv_div]
  apply (log_le_sub_one_of_pos (by positivity)).trans
  rw [← mul_pow,← show endpoint n = π*((n:ℝ)+1) by rfl]
  rw [div_sub_one (by positivity),div_le_div_iff_of_pos_right (by positivity)]
  have h₁ := pow_le_pow_left₀ (show 0 ≤ x (levelHeight n) by linarith)
    (sub_nonneg.mp (angle_product n).1) 2
  have h₂ := pow_le_pow_left₀ ht.le (height_log n) 2
  linarith

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.large_height
#print axioms SuperZeta.RelativeSeries.radius_gt
#print axioms SuperZeta.RelativeSeries.ratio_log
