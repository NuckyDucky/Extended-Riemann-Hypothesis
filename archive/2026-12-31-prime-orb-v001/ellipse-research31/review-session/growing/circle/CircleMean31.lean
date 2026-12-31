import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
namespace E31.CircleMean
open Metric Real

theorem outside_continuous {ρ : ℝ} (_hρ : 0 < ρ) {z : ℂ} (hz : 1 < ρ * ‖z‖) :
    ContinuousOn (fun q : ℂ => (1-q*z)⁻¹) (sphere 0 ρ) := by
  refine (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).inv₀ ?_
  intro q hq he
  have h := congrArg norm (sub_eq_zero.mp he)
  rw [mem_sphere,dist_zero_right] at hq
  change ‖(1:ℂ)‖ = ‖q*z‖ at h
  rw [norm_one,norm_mul,hq] at h
  exact hz.ne h

set_option maxHeartbeats 650000 in
theorem outside {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : 1 < ρ * ‖z‖) :
    Real.circleAverage (fun q : ℂ => (1-q*z)⁻¹) 0 ρ = 0 := by
  let f := fun q : ℂ => q / (q - ρ*z)
  have hf : DiffContOnCl ℂ f (ball 0 |(1:ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_one,closure_ball _ one_ne_zero]
    intro q hq
    have hne : q - (ρ:ℂ)*z ≠ 0 := by
      intro he
      rw [mem_closedBall,dist_zero_right,sub_eq_zero.mp he,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hρ] at hq
      exact hz.not_ge hq
    have hnum : DifferentiableAt ℂ (fun x : ℂ => x) q := differentiableAt_id
    have hden : DifferentiableAt ℂ (fun x : ℂ => x - (ρ:ℂ)*z) q := by fun_prop
    exact (hnum.div hden hne).differentiableWithinAt
  rw [circleAverage_eq_circleAverage_zero_one,← circleAverage_zero_one_congr_inv]
  calc
    _ = Real.circleAverage f 0 1 := by
      apply circleAverage_congr_sphere
      intro q hq
      rw [mem_sphere,dist_zero_right,abs_one] at hq
      have hn : q ≠ 0 := norm_ne_zero_iff.mp (hq.trans_ne one_ne_zero)
      change (1-((ρ:ℂ)*q⁻¹+0)*z)⁻¹ = q / (q - ρ*z)
      rw [← inv_div]
      congr 1
      field_simp
      ring
    _ = 0 := by rw [hf.circleAverage]; simp [f]

theorem term_bound {ρ : ℝ} (a : ℕ → ℂ) (k : ℕ) (q : ℂ) (hq : q ∈ closedBall (0:ℂ) ρ) :
    ‖a k * q^k‖ ≤ ‖a k‖ * ρ^k := by
  rw [mem_closedBall,dist_zero_right] at hq
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq k) (norm_nonneg _)

theorem series_closed {ρ : ℝ} {a : ℕ → ℂ} (ha : Summable (fun k => ‖a k‖ * ρ^k)) :
    ContinuousOn (fun q : ℂ => ∑' k, a k * q^k) (closedBall 0 ρ) := by
  exact continuousOn_tsum (f := fun k q => a k * q^k) (fun k => by fun_prop) ha (term_bound a)

theorem series_continuous {ρ : ℝ} (_hρ : 0 < ρ) {a : ℕ → ℂ}
    (ha : Summable (fun k => ‖a k‖ * ρ^k)) :
    ContinuousOn (fun q : ℂ => ∑' k, a k * q^k) (sphere 0 ρ) :=
  (series_closed ha).mono sphere_subset_closedBall

theorem series_diff {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℂ}
    (ha : Summable (fun k => ‖a k‖ * ρ^k)) :
    DiffContOnCl ℂ (fun q : ℂ => ∑' k, a k * q^k) (ball 0 |ρ|) := by
  rw [abs_of_pos hρ]
  constructor
  · exact Complex.differentiableOn_tsum_of_summable_norm (F := fun k q => a k * q^k)
      ha (fun k => by fun_prop) isOpen_ball fun k q hq => term_bound a k q (ball_subset_closedBall hq)
  rw [closure_ball _ hρ.ne']
  exact series_closed ha

theorem series {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℂ}
    (ha : Summable (fun k => ‖a k‖ * ρ^k)) :
    Real.circleAverage (fun q : ℂ => ∑' k, a k * q^k) 0 ρ = a 0 := by
  rw [(series_diff hρ ha).circleAverage,tsum_eq_single 0]
  · simp
  intro k hk
  simp [zero_pow hk]

#print axioms outside_continuous
#print axioms outside
#print axioms term_bound
#print axioms series_closed
#print axioms series_continuous
#print axioms series_diff
#print axioms series
end E31.CircleMean


