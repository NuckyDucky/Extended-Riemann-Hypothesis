import LiuAverageQuadratic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.NumberTheory.Real.Irrational

/-! Test cancellation using the actual irrational weight.
The multiplicities in the logarithmic derivative are integers. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Topology LiuPrime

theorem theta_irrational : Irrational theta := by
  simpa [theta] using irrational_sqrt_two.div_natCast (by decide : (4 : ℕ) ≠ 0)

theorem split_orders {d m n : ℕ} (hd : d ≠ 0)
    (h : (m:ℂ)*(d:ℂ) = (theta:ℂ)*(n:ℂ)) : m = 0 ∧ n = 0 := by
  have he : theta * n = ((m*d:ℕ):ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    exact h.symm
  by_cases hn : n = 0
  · subst n
    simp [hd] at h
    exact ⟨h,rfl⟩
  exact False.elim ((theta_irrational.mul_natCast hn).ne_nat _ he)

theorem quadratic_orders {m n : ℕ}
    (h : (m:ℂ) + (quadraticFactor:ℂ) * (n:ℂ) = 0) : m = 0 ∧ n = 0 := by
  have hne : (2:ℂ)-(theta:ℂ) ≠ 0 := by
    exact_mod_cast (show (2:ℝ)-theta ≠ 0 by linarith [LiuDifference.theta_range.2])
  rw [quadraticFactor,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sub,
    Complex.ofReal_ofNat] at h
  field_simp at h
  have hh : (m:ℂ)*((2:ℕ):ℂ) = (theta:ℂ)*((m+n:ℕ):ℂ) := by push_cast; linear_combination h
  obtain ⟨h1,h2⟩ := split_orders (by decide : (2:ℕ) ≠ 0) hh
  exact ⟨h1,by omega⟩

/-- Factor out the entire zero order, including a zero of multiplicity
greater than one. The limit is taken away from the pole. -/
theorem log_order {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : f 0 ≠ 0) (z : ℂ) :
    ∃ m : ℕ, (m = 0 ↔ f z ≠ 0) ∧
      (∀ᶠ w in 𝓝[≠] z, f w ≠ 0) ∧
      Tendsto (fun w => (w-z)*logDeriv f w) (𝓝[≠] z) (𝓝 (m:ℂ)) := by
  have ha := hf.analyticAt z
  have hne : ¬ ∀ᶠ w in 𝓝 z, f w = 0 := by
    intro h
    have hall : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
    exact hn (hall.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z) h (Set.mem_univ 0))
  obtain ⟨m,g,hg,hg0,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  have he' : f =ᶠ[𝓝 z] (fun w => (w-z)^m) * g := by
    filter_upwards [he] with w hw using hw
  refine ⟨m,?_,ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left hne,?_⟩
  · have hh := ha.analyticOrderAt_eq_natCast.mpr ⟨g,hg,hg0,he⟩
    rw [← ha.analyticOrderAt_eq_zero,hh,Nat.cast_eq_zero]
  · have h0 : ContinuousAt (logDeriv g) z := hg.deriv.continuousAt.div hg.continuousAt hg0
    have h1 : Tendsto (fun w : ℂ => (m:ℂ) + (w-z)*logDeriv g w) (𝓝[≠] z) (𝓝 (m:ℂ)) := by
      have hh : ContinuousAt (fun w : ℂ => (m:ℂ)+(w-z)*logDeriv g w) z :=
        continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul h0)
      simpa only [sub_self,zero_mul,add_zero] using hh.continuousWithinAt (s:={z}ᶜ) |>.tendsto
    apply h1.congr'
    filter_upwards [logDeriv_congr_nhdsNE (he'.filter_mono nhdsWithin_le_nhds),
      self_mem_nhdsWithin, (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds,
      hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with w hw hnw hgw had
    have hw' : w-z ≠ 0 := sub_ne_zero.mpr hnw
    rw [hw,logDeriv_mul (f:=fun w => (w-z)^m) (g:=g) w (pow_ne_zero m hw') hgw (by fun_prop) had.differentiableAt,
      logDeriv_fun_pow (by fun_prop : DifferentiableAt ℂ (fun w => w-z) w),
      logDeriv_apply (fun w => w-z),deriv_sub_const,deriv_id'']
    field_simp

/-- A continuous extension along any accumulating set forces the weighted
sum of the orders to vanish, even for a boundary point of that set. -/
theorem order_constraint {f g F : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) {S : Set ℂ} {z : ℂ}
    (hz : ∃ᶠ w in 𝓝[≠] z, w ∈ S) (hF : ContinuousWithinAt F S z)
    {u v : ℂ} (he : ∀ w ∈ S, F w * f w * g w +
      u * deriv f w * g w + v * deriv g w * f w = 0) :
    ∃ m n : ℕ, (m = 0 ↔ f z ≠ 0) ∧ (n = 0 ↔ g z ≠ 0) ∧
      u * m + v * n = 0 := by
  obtain ⟨m,hm,hm',ht⟩ := log_order hf hf0 z
  obtain ⟨n,hn,hn',hs⟩ := log_order hg hg0 z
  let l := 𝓝[≠] z ⊓ 𝓟 S
  have : NeBot l := frequently_mem_iff_neBot.mp hz
  have h1 : l ≤ 𝓝[≠] z := inf_le_left
  have h2 : l ≤ 𝓝[S] z := inf_le_inf_right _ nhdsWithin_le_nhds
  have h3 : ∀ᶠ w in l, w ∈ S := mem_inf_of_right (mem_principal.mpr Set.Subset.rfl)
  have h4 : Tendsto (fun w => w-z) l (𝓝 0) := by
    simpa only [id_eq, sub_self] using ((tendsto_id.mono_left
      (h1.trans nhdsWithin_le_nhds)).sub_const z)
  have h5 := (((h4.mul (hF.tendsto.mono_left h2)).add ((ht.mono_left h1).const_mul u)).add
    ((hs.mono_left h1).const_mul v))
  simp only [zero_mul,zero_add] at h5
  refine ⟨m,n,hm,hn,tendsto_nhds_unique_of_eventuallyEq h5
    (tendsto_const_nhds (x:=(0:ℂ))) ?_⟩
  filter_upwards [h3,hm'.filter_mono h1,hn'.filter_mono h1] with w hw hm0 hn0
  simp only [logDeriv_apply]
  field_simp
  linear_combination (w-z)*he w hw

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.quadratic_orders
#print axioms FieldTarget.LiuAverage.log_order
#print axioms FieldTarget.LiuAverage.order_constraint
