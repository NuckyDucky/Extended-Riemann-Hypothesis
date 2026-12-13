import OddDifference

/-!
# The entire correction from the actual levels on Re(s)>0

I subtract the two copies of the reference mode at each level before
summing. This retains the distinguished real square exactly once.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum OddScale Filter Topology Set
open scoped ComplexConjugate
noncomputable section

def realTerm (s : ℂ) : ℂ := ((dottie^2:ℝ):ℂ)^(-s)
def relative (s : ℂ) : ℂ := realTerm s + ∑' n, residual n s

private theorem real_diff : Differentiable ℂ realTerm :=
  differentiable_id.neg.const_cpow (.inl (root_ne_zero (.inl ())))

private theorem term_diff (n : ℕ) : Differentiable ℂ (residual n) := by
  have hp : base n ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    unfold Reference.eigenvalue
    positivity)
  have h₁ : node n ≠ 0 := root_ne_zero (.inr (.inl n))
  have h₂ : conj (node n) ≠ 0 := (map_ne_zero _).mpr h₁
  exact ((differentiable_id.neg.const_cpow (.inl h₁)).add
    (differentiable_id.neg.const_cpow (.inl h₂))).sub
    ((differentiable_id.neg.const_cpow (.inl hp)).const_mul 2)

theorem relative_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ relative s := by
  obtain ⟨a,ha,hl⟩ := exists_between hs
  let B := ‖s‖+1
  let U := {z : ℂ | a < z.re ∧ ‖z‖ < B}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hmem : s ∈ U := ⟨hl,lt_add_one _⟩
  have hd : DifferentiableOn ℂ (fun z => ∑' n : ℕ, residual (n+3) z) U := by
    have hsum := (summable_nat_add_iff 3).mpr (envelope_sum ha B)
    exact Complex.differentiableOn_tsum_of_summable_norm
      (F:=fun i => residual (i+3)) hsum (fun i => (term_diff _).differentiableOn) hU
      (fun i z hz => residual_bound (by omega) ha hz.1.le hz.2.le)
  have hfin : Differentiable ℂ (fun z => ∑ n ∈ Finset.range 3, residual n z) :=
    Differentiable.fun_sum (fun i _ => term_diff i)
  apply ((real_diff.differentiableOn.add (hfin.differentiableOn.add hd)).analyticOnNhd hU s hmem).congr
  filter_upwards [hU.mem_nhds hmem] with z hz
  exact congrArg (fun t => realTerm z + t) ((summable_residual (ha.trans hz.1)).sum_add_tsum_nat_add 3)

theorem relative_agrees {s : ℂ} (hs : 1/2 < s.re) :
    relative s = Reference.entireCorrection 1 s := by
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
  have hr : HasSum (fun n => residual n s)
      (((∑' n, node n ^ (-s)) + ∑' n, conj (node n) ^ (-s)) -
        Spectrum.riemannFactor s * riemannZeta (2*s)) :=
    (hp.hasSum.add hm.hasSum).sub (Reference.reference_hasSum hs)
  unfold relative
  rw [hr.tsum_eq, ← add_sub_assoc, he,continuation,add_sub_cancel_right]

theorem relative_eq {s : ℂ} (hs : 0 < s.re) :
    relative s = Reference.entireCorrection 1 s := by
  let U := {z : ℂ | 0 < z.re}
  have hf : AnalyticOnNhd ℂ relative U := fun _ hz => relative_analytic hz
  have hg : AnalyticOnNhd ℂ (Reference.entireCorrection 1) U :=
    fun z _ => (Reference.entireCorrection_differentiable (by norm_num : (0:ℝ) ≤ 1)).analyticAt z
  have hc : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have h1 : (1:ℂ) ∈ U := by norm_num [U]
  have hh : relative =ᶠ[𝓝 1] Reference.entireCorrection 1 := by
    have ht : {z : ℂ | 1/2 < z.re} ∈ 𝓝 (1:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [ht] with z hz using relative_agrees hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hc h1 hh (show s ∈ U from hs)

theorem relative_hasSum {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n => residual n s) (Reference.entireCorrection 1 s - realTerm s) := by
  rw [← relative_eq hs,relative,add_sub_cancel_left]
  exact (summable_residual hs).hasSum

theorem at_half :
    HasSum (fun n => residual n (1/2)) (Reference.entireCorrection 1 (1/2) - realTerm (1/2)) :=
  relative_hasSum (by norm_num)

theorem critical_quarter (t : ℝ) :
    HasSum (fun n => residual n (1/4 + t*Complex.I))
      (Reference.entireCorrection 1 (1/4 + t*Complex.I) - realTerm (1/4 + t*Complex.I)) :=
  relative_hasSum (by norm_num)

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.relative_analytic
#print axioms SuperZeta.RelativeSeries.relative_agrees
#print axioms SuperZeta.RelativeSeries.relative_eq
#print axioms SuperZeta.RelativeSeries.relative_hasSum
#print axioms SuperZeta.RelativeSeries.at_half
#print axioms SuperZeta.RelativeSeries.critical_quarter
