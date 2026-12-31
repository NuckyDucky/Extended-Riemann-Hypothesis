import Observed31
import Mathlib.Analysis.Meromorphic.Order

noncomputable section
namespace SuperZeta.UnitGrid31
open Filter Metric MellinRootPeeling MellinFilter31 QuartetShiftContinuation
open scoped Topology

theorem mean_unique_on {F K : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn F U)
    (hk : MeromorphicOn K U) (hu : IsPreconnected U) {a : ℂ} (ha : a ∈ U)
    (he : F =ᶠ[𝓝[≠] a] K) {c : ℂ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hs : sphere c |ρ| ⊆ U) :
    Real.circleAverage F c ρ = Real.circleAverage K c ρ := by
  have h0 : meromorphicOrderAt (F-K) a = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [he] with x hx
    exact sub_eq_zero.mpr hx
  apply Real.circleAverage_congr_codiscreteWithin _ hρ
  apply mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr
  intro x hx
  have ht := (hf.sub hk).meromorphicOrderAt_eq_top_of_isPreconnected hu ha (hs hx) h0
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp ht] with y hy
  exact Or.inl (sub_eq_zero.mp hy)

theorem G_meromorphic_disk (r : ℕ) {R : ℝ} (hR : 0 < R) (hu : R * ‖node 1 r‖ < 1) :
    MeromorphicOn (G r) (ball 0 R) := by
  have hs := E31.CircleMean.series_diff hR (rest_summable r hR.le hu)
  rw [abs_of_pos hR] at hs
  have ht : MeromorphicOn (fun q : ℂ => ∑' k, rest r k * q^k) (ball 0 R) := by
    intro q hq
    exact (hs.differentiableOn.analyticOnNhd isOpen_ball q hq).meromorphicAt
  have hp : MeromorphicOn (fun q : ℂ => ∑ j ∈ Finset.range r, amplitude j / (1-q*node 1 j))
      (ball 0 R) := by
    apply MeromorphicOn.fun_sum
    intro j _
    fun_prop
  exact hp.add ht

theorem G_germ (r : ℕ) :
    G r =ᶠ[𝓝 0] (fun q : ℂ => ∑' k : ℕ, data k * q^k) := by
  have hc : ContinuousAt (fun q : ℂ => ‖q‖ * ‖node 1 0‖) 0 := by fun_prop
  have he : ∀ᶠ q : ℂ in 𝓝 0, ‖q‖ * ‖node 1 0‖ < 1 :=
    hc.eventually (gt_mem_nhds (by simp))
  filter_upwards [he] with q hq
  exact (G_coherent (Nat.zero_le r) hq).trans (G_origin q)

theorem node_ge_one (r : ℕ) : 1 ≤ ‖node 1 r‖ := by
  have hp : 0 ≤ (upper r).arg :=
    Complex.arg_nonneg_iff.mpr (UnitSpectrum.levelHeight_spec r).1.le
  rw [node_norm]
  exact Real.one_le_exp (by positivity)

theorem continuation_mean {H : ℂ → ℂ} (hH : MeromorphicOn H (ball 0 1))
    (h0 : H =ᶠ[𝓝 0] (fun q : ℂ => ∑' k : ℕ, data k * q^k))
    {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    Real.circleAverage H 0 ρ = Real.circleAverage (G r) 0 ρ := by
  have hn : 0 < ‖node 1 r‖ := lt_of_lt_of_le zero_lt_one (node_ge_one r)
  obtain ⟨R,hr,hu⟩ := exists_between ((lt_div_iff₀ hn).mpr h.2.2)
  have hR := h.1.trans hr
  have hl : R < 1 := hu.trans_le (div_le_self zero_le_one (node_ge_one r))
  refine mean_unique_on (hH.mono_set (ball_subset_ball hl.le))
    (G_meromorphic_disk r hR ((lt_div_iff₀ hn).mp hu)) (convex_ball _ _).isPreconnected
    (mem_ball_self hR) ((h0.trans (G_germ r).symm).filter_mono nhdsWithin_le_nhds)
    h.1.ne' ?_
  intro x hx
  rw [mem_sphere,abs_of_pos h.1] at hx
  exact mem_ball.mpr (hx.trans_lt hr)

theorem continuation_difference {H : ℂ → ℂ} (hH : MeromorphicOn H (ball 0 1))
    (h0 : H =ᶠ[𝓝 0] (fun q : ℂ => ∑' k : ℕ, data k * q^k))
    {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    Real.circleAverage H 0 ρ - Real.circleAverage H 0 σ = amplitude r := by
  rw [continuation_mean hH h0 h,continuation_mean hH h0 g,mean_difference h g]

theorem continuation_root {H : ℂ → ℂ} (hH : MeromorphicOn H (ball 0 1))
    (h0 : H =ᶠ[𝓝 0] (fun q : ℂ => ∑' k : ℕ, data k * q^k))
    {r : ℕ} {ρ σ : ℝ} (h : Annulus r ρ) (g : Annulus (r+1) σ) :
    (Real.circleAverage H 0 ρ - Real.circleAverage H 0 σ)^(-2:ℤ) = upper r := by
  rw [continuation_difference hH h0 h g,amplitude_root]

theorem continuation_two_circles (r : ℕ) :
    ∃ ρ σ : ℝ, 0 < ρ ∧ ρ < σ ∧ σ < 1 ∧ Annulus r ρ ∧ Annulus (r+1) σ ∧
      ∀ H : ℂ → ℂ, MeromorphicOn H (ball 0 1) →
      H =ᶠ[𝓝 0] (fun q : ℂ => ∑' k : ℕ, data k * q^k) →
      (Real.circleAverage H 0 ρ - Real.circleAverage H 0 σ)^(-2:ℤ) = upper r := by
  obtain ⟨ρ,h⟩ := annulus_exists r
  obtain ⟨σ,g⟩ := annulus_exists (r+1)
  have hσ : σ < 1 := (le_mul_of_one_le_right g.1.le (node_ge_one _)).trans_lt g.2.2
  exact ⟨ρ,σ,h.1,annulus_order h g,hσ,h,g,fun _ hH h0 => continuation_root hH h0 h g⟩

#print axioms mean_unique_on
#print axioms G_meromorphic_disk
#print axioms G_germ
#print axioms node_ge_one
#print axioms continuation_mean
#print axioms continuation_difference
#print axioms continuation_root
#print axioms continuation_two_circles
end SuperZeta.UnitGrid31
