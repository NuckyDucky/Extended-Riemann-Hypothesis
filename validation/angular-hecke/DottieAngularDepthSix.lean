import DottieAngularEuler73
import ArchivedDottieHeight

/-! Four explicit powers of the angular value of (8+3i), and the signed
remainder test on the archived level-six disk. -/

namespace GaussianAngular73.DottieOrbit.DepthSix

open Complex Set SuperZeta.StirlingCorrection
noncomputable section

abbrev center := dottieScaledRightCenter dottieHeight 6
abbrev radius := dottieScaledRadius 6
abbrev point (a : Circle) := boundaryPoint center radius a
def exponents : Finset ℕ := {11, 12, 23, 35}

theorem disk_parameters :
    center.re = 129/256 ∧ center.im = dottieHeight - 1/512 ∧ radius = 31/8192 := by
  norm_num [dottieScaledRightCenter, dottieScaledRadius, dottieRingScale]

theorem disk_bounds {w : ℂ} (hw : w ∈ Metric.closedBall center radius) :
    4097/8192 ≤ w.re ∧ w.re ≤ 4159/8192 ∧
    4500000000000 < w.im ∧ w.im < 5000000000000 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hr := abs_le.mp ((Complex.abs_re_le_norm (w-center)).trans hw)
  have hi := abs_le.mp ((Complex.abs_im_le_norm (w-center)).trans hw)
  rw [Complex.sub_re, disk_parameters.1, disk_parameters.2.2] at hr
  rw [Complex.sub_im, disk_parameters.2.1, disk_parameters.2.2] at hi
  obtain ⟨hl, hu⟩ := dottieHeight_enclosure
  obtain ⟨h₁,h₂⟩ := hr
  obtain ⟨h₃,h₄⟩ := hi
  constructor <;> [linarith; exact ⟨by linarith, by linarith, by linarith⟩]

private def numerator : GaussianInt := ⟨721, 5280⟩
private def difference (n : ℕ) (x y : ℤ) : GaussianInt :=
  numerator ^ n - (5329 : GaussianInt) ^ n * ⟨x,y⟩

private theorem mark_num : (primeMark : ℂ) = GaussianInt.toComplex numerator / 5329 := by
  rw [show (primeMark : ℂ) = (721 + 5280 * I) / 5329 from fourth_value]
  norm_num [numerator, GaussianInt.toComplex_def']

private def closeTest (n : ℕ) (x y : ℤ) : Prop :=
  144 * ((difference n x y).re ^ 2 + (difference n x y).im ^ 2) <
    ((5329 : ℤ) ^ n) ^ 2

private theorem close_from_test (n : ℕ) (x y : ℤ) (h : closeTest n x y) :
    ‖(primeMark : ℂ)^n - GaussianInt.toComplex ⟨x,y⟩‖ < 1/12 := by
  let v := difference n x y
  have hd : (0 : ℝ) < (5329 : ℝ)^n := by positivity
  have hq : (144 : ℝ) * ((v.re : ℝ)^2 + (v.im : ℝ)^2) < ((5329 : ℝ)^n)^2 := by
    exact_mod_cast (show (144 : ℤ) * (v.re^2 + v.im^2) < ((5329 : ℤ)^n)^2 from h)
  have hn : ‖GaussianInt.toComplex v‖^2 = (v.re : ℝ)^2 + (v.im : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, GaussianInt.toComplex_def₂]
    ring
  have he : (primeMark : ℂ)^n - GaussianInt.toComplex ⟨x,y⟩ =
      GaussianInt.toComplex v / (5329 : ℂ)^n := by
    rw [mark_num, div_pow]
    dsimp only [v, difference]
    rw [map_sub, map_mul, map_pow, map_pow, map_ofNat]
    field_simp
  rw [he, norm_div, norm_pow, show ‖(5329 : ℂ)‖ = (5329 : ℝ) by norm_num, div_lt_iff₀ hd]
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [hn, hq]

private theorem cardinal_coverage (z : Circle) :
    ∃ q ∈ ({(1:ℂ), -1, I, -I} : Finset ℂ), ‖(z:ℂ)-q‖ < 4/5 := by
  have hu := Complex.sq_norm (z:ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at hu
  have hmax : 7/10 ≤ (z:ℂ).re ∨ (z:ℂ).re ≤ -(7/10) ∨
      7/10 ≤ (z:ℂ).im ∨ (z:ℂ).im ≤ -(7/10) := by
    by_contra! ht
    obtain ⟨a,b,c,d⟩ := ht
    nlinarith [mul_pos (sub_pos.mpr a) (by linarith : 0 < (7/10 : ℝ) + (z:ℂ).re),
      mul_pos (sub_pos.mpr c) (by linarith : 0 < (7/10 : ℝ) + (z:ℂ).im)]
  have hsq (q : ℂ) : ‖(z:ℂ)-q‖^2 =
      ((z:ℂ).re-q.re)^2 + ((z:ℂ).im-q.im)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rcases hmax with h | h | h | h
  · refine ⟨1, by simp, (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4/5)).mp ?_⟩
    rw [hsq]; norm_num; nlinarith
  · refine ⟨-1, by simp, (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4/5)).mp ?_⟩
    rw [hsq]; norm_num; nlinarith
  · refine ⟨I, by simp, (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4/5)).mp ?_⟩
    rw [hsq]; norm_num; nlinarith
  · refine ⟨-I, by simp, (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4/5)).mp ?_⟩
    rw [hsq]; norm_num; nlinarith

theorem four_power_cover (z : Circle) :
    ∃ n ∈ exponents, ‖(z:ℂ)-(primeMark:ℂ)^n‖ < 53/60 := by
  obtain ⟨q,hq,hz⟩ := cardinal_coverage z
  have hnext : ∃ n ∈ exponents, ‖(primeMark:ℂ)^n-q‖ < 1/12 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨35, by decide, ?_⟩
      simpa [GaussianInt.toComplex_def'] using
        close_from_test 35 1 0 (by unfold closeTest; decide +kernel)
    · refine ⟨11, by decide, ?_⟩
      simpa [GaussianInt.toComplex_def'] using
        close_from_test 11 (-1) 0 (by unfold closeTest; decide +kernel)
    · refine ⟨23, by decide, ?_⟩
      simpa [GaussianInt.toComplex_def'] using
        close_from_test 23 0 1 (by unfold closeTest; decide +kernel)
    · refine ⟨12, by decide, ?_⟩
      simpa [GaussianInt.toComplex_def'] using
        close_from_test 12 0 (-1) (by unfold closeTest; decide +kernel)
  obtain ⟨n,hn,hd⟩ := hnext
  have ht := dist_triangle (z:ℂ) q ((primeMark:ℂ)^n)
  simp only [dist_eq_norm] at ht
  rw [norm_sub_rev] at hd
  exact ⟨n, hn, by linarith⟩

private theorem point_distance (a b : Circle) :
    ‖point a - point b‖ = radius * ‖(a:ℂ)-(b:ℂ)‖ := by
  have he : point a-point b = (radius:ℂ)*((a:ℂ)-(b:ℂ)) := by unfold point boundaryPoint; ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  rw [disk_parameters.2.2]; norm_num

/-- b bounds the loss in the signed remainder at the four samples. L bounds
its change per unit distance on the boundary. The level and radius are fixed. -/
theorem signed_remainder_disk {F S : ℂ → ℂ} {s b L : ℝ}
    (analytic : DifferentiableOn ℂ F (Complex.re ⁻¹' Ioo (0:ℝ) 1))
    (smooth_floor : ∀ a, s ≤ (S (point a)).re)
    (sample_loss : ∀ n ∈ exponents, -b ≤ ((F-S) (point (primeMark^n))).re)
    (variation : ∀ a d, ((F-S) (point d)).re - ((F-S) (point a)).re ≤
      L * ‖point a-point d‖)
    (hL : 0 ≤ L) (budget : b + (53/60)*(31/8192)*L < s) :
    (∀ a, s - (b + (53/60)*(31/8192)*L) ≤ (F (point a)).re) ∧
    ∀ w ∈ Metric.closedBall center radius, F w ≠ 0 := by
  have bound (a : Circle) : s - (b + (53/60)*(31/8192)*L) ≤ (F (point a)).re := by
    obtain ⟨n,hn,hclose⟩ := four_power_cover a
    have hv := variation a (primeMark^n)
    rw [point_distance, disk_parameters.2.2, Circle.coe_pow] at hv
    have hc := mul_le_mul_of_nonneg_left hclose.le
      (mul_nonneg hL (by norm_num : (0:ℝ) ≤ 31/8192))
    have hs := sample_loss n hn
    simp only [Pi.sub_apply, Complex.sub_re] at hv hs
    linarith [smooth_floor a]
  refine ⟨bound, fun w hw => dottie_disk_from_prime_tail (axis := -I) 0 analytic
    (sub_pos.mpr budget) (fun k => ?_) hw⟩
  have hb := bound (primeMark ^ (0+k))
  simpa [Complex.mul_im] using (neg_le_neg hb)

/-- An explicitly measured loss on a single side of the boundary suffices. -/
theorem uniform_loss_disk {F S : ℂ → ℂ} {s b : ℝ}
    (analytic : DifferentiableOn ℂ F (Complex.re ⁻¹' Ioo (0:ℝ) 1))
    (hs : ∀ a, s ≤ (S (point a)).re)
    (loss : ∀ a, -b ≤ ((F-S) (point a)).re) (budget : b < s) :
    ∀ w ∈ Metric.closedBall center radius, F w ≠ 0 := by
  intro w hw
  apply dottie_disk_from_prime_tail (axis := -I) 0 analytic (sub_pos.mpr budget) _ hw
  intro k
  let a := primeMark ^ (0+k)
  have h := loss a
  simp only [Pi.sub_apply, Complex.sub_re] at h
  have hb : s-b ≤ (F (point a)).re := by linarith [hs a]
  simpa [a, Complex.mul_im] using (neg_le_neg hb)

#print axioms disk_parameters
#print axioms disk_bounds
#print axioms four_power_cover
#print axioms signed_remainder_disk
#print axioms uniform_loss_disk

end
end GaussianAngular73.DottieOrbit.DepthSix
