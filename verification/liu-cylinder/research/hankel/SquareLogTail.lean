import SquareRemoval
import Mathlib.Analysis.Complex.Liouville

/-! Uniform control of the remaining Taylor coefficients from a single
logarithm on the disk. The local series is that of minus the logarithmic
derivative at a-z, as in LiuNewtonShell. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Topology Metric Complex Newton

private theorem coeff_le_unit {g : ℂ → ℂ} {R M : ℝ} (hR : 1 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ ≤ M)
    (n : ℕ) : ‖coeff g n‖ ≤ M := by
  have hcl : DiffContOnCl ℂ g (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 one_ne_zero]
    exact hg.mono (closedBall_subset_ball hR)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos hcl
    (fun z hz => hb z (by simpa [mem_sphere] using hz))
  rw [one_pow,div_one,raw_coeff,norm_mul,Complex.norm_natCast] at h
  exact le_of_mul_le_mul_left h (by positivity : (0:ℝ) < n.factorial)

theorem residual_estimate {a R δ : ℝ} {G : ℂ → ℂ} {c : ℕ → ℂ}
    (hR : 4 ≤ R) (hd : 0 < δ) (hG : Differentiable ℂ G) (ha : G a ≠ 0)
    (hne : ∀ z : ℂ, ‖z‖ ≤ R → G (a-z) ≠ 0)
    (hb : ∀ z : ℂ, ‖z‖ = 2*R → ‖G (a-z)/G a‖ ≤ Real.exp (δ*R))
    (hc : LocalSeries G a c) (k : ℕ) :
    ‖c k‖ ≤ ((k:ℝ)+1)*(16*δ) := by
  let q (z : ℂ) := G (a-z) / G a
  have hr : 0 < R := by linarith
  have hq : Differentiable ℂ q :=
    (hG.comp ((differentiable_const (a:ℂ)).sub differentiable_id)).div_const _
  have hqn (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : q z ≠ 0 :=
    div_ne_zero (hne z (mem_ball_zero_iff.mp hz).le) ha
  have hq0 : q 0 = 1 := by simp [q,ha]
  have hsmall (z : ℂ) (hz : z ∈ ball (0:ℂ) (R/2)) : ‖q z‖ < Real.exp (2*δ*R) := by
    apply lt_of_le_of_lt _ (Real.exp_lt_exp.mpr (show δ*R < 2*δ*R by nlinarith))
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball (0:ℂ) (2*R))
      isBounded_ball hq.diffContOnCl
    · rw [frontier_ball _ (by positivity : 2*R ≠ 0)]
      exact fun w hw => hb w (by simpa [mem_sphere] using hw)
    · exact subset_closure (ball_subset_ball (by linarith : R/2 ≤ 2*R) hz)
  obtain ⟨g,hg,hg0,he⟩ := SuperZeta.DiskLog.disk_log hr hq.differentiableOn hqn hq0
  have hr' : 1 < R/2 := by linarith
  have hunit (z : ℂ) (hz : ‖z‖ = 1) : ‖g z‖ ≤ 16*δ := by
    have hre (w : ℂ) (hw : w ∈ ball (0:ℂ) (R/2)) : (g w).re < 2*δ*R := by
      rw [← Real.exp_lt_exp,← Complex.norm_exp,he w hw]
      exact hsmall w hw
    apply (SuperZeta.DiskRigidity.norm_le_of_re_lt (by positivity) (by positivity) hg hg0
      hre (z:=z) (by linarith)).trans
    rw [hz,div_le_iff₀ (by linarith : 0 < R/2-1)]
    nlinarith [mul_le_mul_of_nonneg_left hR hd.le]
  have hlog : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n => c n*z^n) (deriv g z) := by
    filter_upwards [hc,ball_mem_nhds (0:ℂ) (half_pos hr)] with z hsum hz
    have hm : (fun w => Complex.exp (g w)) =ᶠ[𝓝 z] q := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact he w hw
    have dg := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have dq := dg.cexp.congr_of_eventuallyEq hm.symm
    have hqz := hqn z (ball_subset_ball (by linarith : R/2 ≤ R) hz)
    have ht : deriv g z = logDeriv q z := by
      rw [logDeriv_apply,dq.deriv,he z hz,mul_div_cancel_left₀ _ hqz]
    have hdq := (((hG ((a:ℂ)-z)).hasDerivAt).comp z
      ((hasDerivAt_id' z).const_sub (a:ℂ))).div_const (G a)
    have hgz := hne z (by linarith [mem_ball_zero_iff.mp hz])
    have eq : logDeriv q z = -logDeriv G (a-z) := by
      rw [logDeriv_apply,show deriv q z = _ from hdq.deriv,logDeriv_apply]
      unfold q
      field_simp
    rwa [ht,eq]
  rw [← (from_series hlog).2 k,coeff_deriv,norm_mul,
    show ‖(k:ℂ)+1‖ = (k:ℝ)+1 by simpa using Complex.norm_of_nonneg (show 0 ≤ (k:ℝ)+1 by positivity)]
  exact mul_le_mul_of_nonneg_left (coeff_le_unit hr' hg hunit _) (by positivity)

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.residual_estimate
