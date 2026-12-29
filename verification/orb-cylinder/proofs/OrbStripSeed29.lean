import OrbStripDisk29
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Both marked seeds enter the disk, and the unbounded right edge of
the parameter region admits a direct exponential estimate. -/

noncomputable section
namespace OrbStrip
open Metric Set

def centerPoint : ℂ := ((1/4 : ℝ) : ℂ)

theorem center_norm : ‖centerPoint‖ = (1:ℝ)/4 := by
  norm_num [centerPoint]

theorem small_mem {R : ℝ} (hR : 0.85 < R) {z : ℂ} (h : ‖z‖ ≤ 0.6) :
    z ∈ ball centerPoint R := by
  rw [mem_ball, dist_eq_norm_sub]
  exact (norm_sub_le z centerPoint).trans_lt (by rw [center_norm]; linarith)

theorem plane_sq (z : ℂ) : ‖z‖ ^ 2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem shifted_sq (z : ℂ) : ‖z-centerPoint‖ ^ 2 = (z.re-1/4)^2 + z.im^2 := by
  simp only [plane_sq, centerPoint, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero]

theorem param_norm {L : ℂ} (hx : 0.6 ≤ L.re) (hy : |L.im| ≤ 0.51) :
    ‖L‖ ≤ L.re + 0.2 := by
  have hy' : L.im^2 ≤ 0.51^2 := by nlinarith [sq_abs L.im,abs_nonneg L.im]
  nlinarith [plane_sq L, norm_nonneg L]

theorem ret_norm (L z : ℂ) :
    ‖ret L z‖ = ‖L‖ / Real.exp (L * Complex.exp z).re := by
  rw [ret,norm_mul,Complex.norm_exp,neg_mul,Complex.neg_re,Real.exp_neg,div_eq_mul_inv]

theorem exp_input (L z : ℂ) :
    (L * Complex.exp z).re =
      Real.exp z.re * (L.re * Real.cos z.im - L.im * Real.sin z.im) := by
  rw [Complex.mul_re,Complex.exp_re,Complex.exp_im]
  ring

theorem large_seed {L : ℂ} (hx : 0.6 ≤ L.re) (hy : |L.im| ≤ 0.51) :
    ‖ret L L‖ ≤ 0.6 := by
  have hy' : L.im^2 ≤ 0.51^2 := by nlinarith [sq_abs L.im,abs_nonneg L.im]
  have hsin : L.im * Real.sin L.im ≤ 0.51^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,pow_two]
    exact mul_le_mul hy (Real.abs_sin_le_abs.trans hy) (abs_nonneg _) (by norm_num)
  have hcos : 0.86 ≤ Real.cos L.im := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := L.im)]
  have hl : (1+L.re)*(0.86*L.re-0.51^2) ≤ (L * Complex.exp L).re := by
    rw [exp_input]
    apply mul_le_mul (by linarith [Real.add_one_le_exp L.re]) _
      (by linarith) (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left hcos (show 0 ≤ L.re by linarith)]
  rw [ret_norm, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [param_norm hx hy, Real.add_one_le_exp (L * Complex.exp L).re,
    sq_nonneg (L.re - 0.62)]


theorem seeds {L : ℂ} {R : ℝ} (hR : 0.85 < R) (hx : 0 ≤ L.re) (hy : |L.im| ≤ 0.51) :
    (0 : ℂ) ∈ closedBall centerPoint R ∧
      (L ∈ closedBall centerPoint R ∨ ret L L ∈ closedBall centerPoint R) := by
  refine ⟨ball_subset_closedBall (small_mem hR (by norm_num)),?_⟩
  by_cases h : 0.6 ≤ L.re
  · exact Or.inr (ball_subset_closedBall (small_mem hR (large_seed h hy)))
  left
  rw [mem_closedBall, dist_eq_norm_sub]
  have hy' : L.im^2 ≤ 0.51^2 := by nlinarith [sq_abs L.im,abs_nonneg L.im]
  have hx' : (L.re-1/4)^2 ≤ 0.35^2 := by nlinarith
  nlinarith [shifted_sq L]

theorem right_edge {z L : ℂ} {R : ℝ} (hx : 32 ≤ L.re) (hy : |L.im| ≤ 0.51)
    (hz : z ∈ closedBall centerPoint R) (hr : R ≤ 0.86) : ‖ret L z‖ ≤ 0.6 := by
  rw [mem_closedBall, dist_eq_norm_sub] at hz
  have hrz := (Complex.abs_re_le_norm (z-centerPoint)).trans (hz.trans hr)
  have hiz := (Complex.abs_im_le_norm (z-centerPoint)).trans (hz.trans hr)
  simp only [centerPoint, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] at hrz hiz
  have hsin : L.im * Real.sin z.im ≤ 0.51 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul hy (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hcos : 0.63 ≤ Real.cos z.im := by
    have hi : z.im^2 ≤ 0.86^2 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
    linarith [Real.one_sub_sq_div_two_le_cos (x := z.im)]
  have he : 0.39 ≤ Real.exp z.re := by
    linarith [(abs_le.mp hrz).1, Real.add_one_le_exp z.re]
  have hm : 0.63*L.re-0.51 ≤ L.re*Real.cos z.im - L.im*Real.sin z.im := by
    linarith [mul_le_mul_of_nonneg_left hcos (show 0 ≤ L.re by linarith)]
  have hin : 0.23 * L.re ≤ (L * Complex.exp z).re := by
    rw [exp_input]
    exact le_trans (by linarith)
      (mul_le_mul he hm (by linarith) (Real.exp_pos _).le)
  have hpow := Real.pow_div_factorial_le_exp (0.23*L.re) (by linarith) 3
  norm_num [Nat.factorial] at hpow
  have h3 := mul_le_mul_of_nonneg_left
    (show (32:ℝ)^2 ≤ L.re^2 by nlinarith) (show 0 ≤ L.re by linarith)
  rw [ret_norm, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [param_norm (L := L) (by linarith) hy, Real.exp_le_exp.mpr hin]

theorem captured_large {L : ℂ} (hx : 32 ≤ L.re) (hy : |L.im| ≤ 0.51) :
    captured L := by
  obtain ⟨h0,h1⟩ := seeds (R := 0.86) (by norm_num) (by linarith) hy
  refine capture_by_disk (by norm_num) ?_ h0 h1
  exact fun _ hz => small_mem (by norm_num) (right_edge hx hy hz le_rfl)

end OrbStrip

#print axioms OrbStrip.seeds
#print axioms OrbStrip.right_edge
#print axioms OrbStrip.captured_large
