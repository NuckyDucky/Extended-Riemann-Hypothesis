import OddGridEquality

/-!
# Two convergent series and the order of their contact

I use the same Dottie term and the same conjugate pairs in both series.
They cancel even before taking the limit. In the open half-strip the
remaining factor preserves the order of each ordinary zeta zero.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum Multiplicity Filter Topology Finset
noncomputable section

def twoGridFactor (s : ℂ) : ℂ :=
  2 * (Real.pi:ℂ) ^ (-(2*s)) * ((2:ℂ) ^ (2*s) - 2)

theorem two_grid_prefix (s : ℂ) (N : ℕ) :
    (realTerm s + ∑ n ∈ range N, integerResidual n s) -
      (realTerm s + ∑ n ∈ range N, residual n s) =
    ∑ n ∈ range N, 2 * (base n ^ (-s) - grid n ^ (-s)) := by
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  unfold integerResidual residual
  ring

theorem two_grid_sum {s : ℂ} (h₀ : 0 < s.re) :
    HasSum (fun n => 2 * (base n ^ (-s) - grid n ^ (-s)))
      (integerSeries s - relative s) := by
  rw [integerSeries,relative,add_sub_add_left_eq_sub]
  have hg := grid_summable (s:=s) (by linarith)
  exact (hg.hasSum.sub (summable_residual h₀).hasSum).congr_fun (fun n => by
    unfold integerResidual residual
    ring)

theorem two_grid_difference {s : ℂ} (h₀ : 0 < s.re) (hne : 2*s ≠ 1) :
    integerSeries s - relative s = twoGridFactor s * riemannZeta (2*s) := by
  rw [grid_eq (by linarith) hne, relative_eq h₀, gridDifference, continuation,
    Spectrum.riemannFactor, twoGridFactor]
  ring

theorem two_grid_factor_ne {s : ℂ} (h₁ : s.re < 1/2) : twoGridFactor s ≠ 0 := by
  have hr : (2*s).re < 1 := by simp [two_mul]; linarith
  have hnorm : ‖(2:ℂ) ^ (2*s)‖ < 2 := by
    calc
      _ = (2:ℝ) ^ (2*s).re := by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) (2*s)
      _ < (2:ℝ) ^ (1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hr
      _ = 2 := Real.rpow_one _
  have htwo : (2:ℂ) ^ (2*s) ≠ 2 := by
    intro h
    rw [h] at hnorm
    norm_num at hnorm
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hp))) (sub_ne_zero.mpr htwo)

theorem two_grid_iff {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1/2) :
    integerSeries s = relative s ↔ riemannZeta (2*s) = 0 := by
  rw [← sub_eq_zero,two_grid_difference h₀ (doubled_ne_pole h₁),
    mul_eq_zero,or_iff_right (two_grid_factor_ne h₁)]

private theorem factor_analytic (s : ℂ) : AnalyticAt ℂ twoGridFactor s := by
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold twoGridFactor
  simp only [Complex.cpow_def_of_ne_zero hp, Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ)≠0)]
  fun_prop

theorem two_grid_order {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1/2) :
    analyticOrderAt (fun z => integerSeries z - relative z) s =
      analyticOrderAt riemannZeta (2*s) := by
  have he : (fun z => integerSeries z - relative z) =ᶠ[𝓝 s]
      twoGridFactor * (riemannZeta ∘ fun z : ℂ => 2*z) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h₀),
      Complex.continuous_re.continuousAt.eventually (gt_mem_nhds h₁)] with z hz hz'
    exact two_grid_difference hz (doubled_ne_pole hz')
  have hz := analytic_zeta (doubled_ne_pole h₁)
  rw [analyticOrderAt_congr he, analyticOrderAt_mul (factor_analytic s)
    (hz.comp (scale_analytic 2 s)),
    (factor_analytic s).analyticOrderAt_eq_zero.mpr (two_grid_factor_ne h₁), zero_add]
  exact scale_order (by norm_num) hz

theorem two_grid_quarter (t : ℝ) :
    (integerSeries (1/4 + t*Complex.I) = relative (1/4 + t*Complex.I) ↔
      riemannZeta (1/2 + 2*t*Complex.I) = 0) ∧
    analyticOrderAt (fun z => integerSeries z - relative z) (1/4 + t*Complex.I) =
      analyticOrderAt riemannZeta (1/2 + 2*t*Complex.I) := by
  rw [show (1/2 + 2*t*Complex.I:ℂ) = 2*(1/4 + t*Complex.I) by ring]
  exact ⟨two_grid_iff (by norm_num) (by norm_num), two_grid_order (by norm_num) (by norm_num)⟩

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.two_grid_prefix
#print axioms SuperZeta.RelativeSeries.two_grid_sum
#print axioms SuperZeta.RelativeSeries.two_grid_difference
#print axioms SuperZeta.RelativeSeries.two_grid_factor_ne
#print axioms SuperZeta.RelativeSeries.two_grid_iff
#print axioms SuperZeta.RelativeSeries.two_grid_order
#print axioms SuperZeta.RelativeSeries.two_grid_quarter
