import OddGridReference
import OddIntegerSeries

/-!
# The continuation of the actual integer-subtracted levels

I determine the analytic function first where both series converge
absolutely, then use analytic uniqueness on the larger half-plane.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum OddScale Filter Topology Set
open scoped ComplexConjugate
noncomputable section

theorem grid_agrees {s : ℂ} (hs : 1/2 < s.re) :
    integerSeries s = gridDifference s := by
  let f := fun j => squaredRoot j ^ (-s)
  have h := root_hasSum_halfPlane hs
  have hp : Summable (fun n => node n ^ (-s)) :=
    (h.summable.comp_injective Sum.inr_injective).comp_injective Sum.inl_injective
  have hm : Summable (fun n => conj (node n) ^ (-s)) :=
    (h.summable.comp_injective Sum.inr_injective).comp_injective Sum.inr_injective
  have hg : HasSum f (realTerm s +
      ((∑' n, node n ^ (-s)) + ∑' n, conj (node n) ^ (-s))) :=
    HasSum.sum (f:=f) (hasSum_unique (f ∘ Sum.inl))
      (HasSum.sum (f:=f ∘ Sum.inr) hp.hasSum hm.hasSum)
  have he : realTerm s + ((∑' n, node n ^ (-s)) + ∑' n, conj (node n) ^ (-s)) =
      continuation s := hg.unique h
  have hr : HasSum (fun n => integerResidual n s)
      (((∑' n, node n ^ (-s)) + ∑' n, conj (node n) ^ (-s)) -
        2*(Real.pi:ℂ)^(-(2*s))*riemannZeta (2*s)) :=
    (hp.hasSum.add hm.hasSum).sub (grid_reference hs)
  rw [integerSeries,hr.tsum_eq, ← add_sub_assoc,he,gridDifference]

theorem grid_continues {s : ℂ} (hs : -(1/2) < s.re) :
    integerSeries s = integerContinuation s := by
  let U := {z : ℂ | -(1/2) < z.re}
  have hf : AnalyticOnNhd ℂ integerSeries U := fun _ hz => integer_analytic hz
  have hg : AnalyticOnNhd ℂ integerContinuation U :=
    fun z _ => continuation_diff.analyticAt z
  have hc : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reLm.isLinear (-(1/2))).isPreconnected
  have h1 : (1:ℂ) ∈ U := by norm_num [U]
  have hh : integerSeries =ᶠ[𝓝 1] integerContinuation := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (1/2:ℝ) < (1:ℂ).re by norm_num))] with z hz
    change 1/2 < z.re at hz
    refine (grid_agrees hz).trans (integer_off_pole ?_).symm
    intro he
    have hh := congrArg Complex.re he
    simp [two_mul] at hh
    linarith
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hc h1 hh hs

theorem grid_eq {s : ℂ} (hs : -(1/2) < s.re) (hne : 2*s ≠ 1) :
    integerSeries s = gridDifference s :=
  (grid_continues hs).trans (integer_off_pole hne)

theorem grid_half : integerSeries (1/2) =
    Reference.entireCorrection 1 (1/2) + 4*Complex.log 2/(Real.pi:ℂ) :=
  (grid_continues (by norm_num : -(1/2) < (1/2:ℂ).re)).trans integer_at_pole

theorem grid_zero : integerSeries 0 = 1 :=
  (grid_eq (by norm_num : -(1/2) < (0:ℂ).re) (by norm_num)).trans gridDifference_zero

theorem grid_deriv_zero : HasDerivAt integerSeries 0 0 := by
  apply gridDifference_deriv_zero.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show -(1/2:ℝ) < (0:ℂ).re by norm_num)),
    Complex.continuous_re.continuousAt.eventually
    (gt_mem_nhds (show (0:ℂ).re < 1/2 by norm_num))] with z h₁ h₂
  exact grid_eq h₁ (Multiplicity.doubled_ne_pole h₂)

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.grid_agrees
#print axioms SuperZeta.RelativeSeries.grid_continues
#print axioms SuperZeta.RelativeSeries.grid_eq
#print axioms SuperZeta.RelativeSeries.grid_half
#print axioms SuperZeta.RelativeSeries.grid_zero
#print axioms SuperZeta.RelativeSeries.grid_deriv_zero
