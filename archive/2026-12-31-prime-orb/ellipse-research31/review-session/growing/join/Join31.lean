import Unique31
import UnitDisk31

noncomputable section
namespace SuperZeta.UnitGrid31
open Filter Metric MellinFilter31 QuartetShiftContinuation
open scoped Topology

theorem H_meromorphic : MeromorphicOn H (ball 0 1) := by
  intro q hq
  rw [mem_ball,dist_zero_right] at hq
  obtain ⟨r,h,he⟩ := H_local hq
  have hn : 0 < ‖node 1 r‖ := lt_of_lt_of_le zero_lt_one (node_ge_one r)
  obtain ⟨R,hl,hu⟩ := exists_between ((lt_div_iff₀ hn).mpr h)
  have hm := G_meromorphic_disk r ((norm_nonneg q).trans_lt hl) ((lt_div_iff₀ hn).mp hu)
  have hqR : q ∈ ball (0:ℂ) R := by rwa [mem_ball,dist_zero_right]
  exact (hm q hqR).congr (he.symm.filter_mono nhdsWithin_le_nhds)

theorem germ_from_hasSum {K : ℂ → ℂ}
    (h : ∀ᶠ q : ℂ in 𝓝 0, HasSum (fun k : ℕ => data k * q^k) (K q)) :
    K =ᶠ[𝓝 0] (fun q : ℂ => ∑' k : ℕ, data k * q^k) := by
  filter_upwards [h] with q hq
  exact hq.tsum_eq.symm

theorem canonical_mean {K : ℂ → ℂ} (hm : MeromorphicOn K (ball 0 1))
    (hs : ∀ᶠ q : ℂ in 𝓝 0, HasSum (fun k : ℕ => data k * q^k) (K q))
    {ρ : ℝ} (hp : 0 < ρ) (hu : ρ < 1) :
    Real.circleAverage K 0 ρ = Real.circleAverage H 0 ρ := by
  have he := (germ_from_hasSum hs).trans (germ_from_hasSum unified_recovery.1).symm
  refine mean_unique_on hm H_meromorphic (convex_ball _ _).isPreconnected
    (mem_ball_self zero_lt_one) (he.filter_mono nhdsWithin_le_nhds) hp.ne' ?_
  intro q hq
  rw [mem_sphere,abs_of_pos hp] at hq
  exact mem_ball.mpr (hq.trans_lt hu)

theorem radius_sequence :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop (𝓝 1) ∧
      ∀ j, 0 < R j ∧ R j < 1 ∧ Annulus j (R j) := by
  choose R h using annulus_exists
  have hmono : StrictMono R := strictMono_nat_of_lt_succ fun j => annulus_order (h j) (h (j+1))
  have hu (j) : R j < 1 :=
    (le_mul_of_one_le_right (h j).1.le (node_ge_one j)).trans_lt (h j).2.2
  refine ⟨R,hmono,?_,fun j => ⟨(h j).1,hu j,h j⟩⟩
  have hp : Tendsto (fun j : ℕ => j-1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+1)] with j hj
    omega
  have ht := (modulus_limit.comp hp).inv₀ one_ne_zero
  rw [inv_one] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun j => (hu j).le)
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hn : 0 < ‖node 1 (j-1)‖ := zero_lt_one.trans_le (node_ge_one _)
  have hb := (h j).2.1 (j-1) (by omega)
  have hc : 1 / ‖node 1 (j-1)‖ < R j := (div_lt_iff₀ hn).mpr hb
  rw [one_div] at hc
  exact hc.le

theorem meromorphic_recovery :
    ∃ F : ℂ → ℂ, MeromorphicOn F (ball 0 1) ∧
      (∀ᶠ q : ℂ in 𝓝 0, HasSum (fun k : ℕ => data k * q^k) (F q)) ∧
      ∀ j : ℕ, ∃ ρ σ : ℝ, 0 < ρ ∧ ρ < σ ∧ σ < 1 ∧
        ∀ K : ℂ → ℂ, MeromorphicOn K (ball 0 1) →
          (∀ᶠ q : ℂ in 𝓝 0, HasSum (fun k : ℕ => data k * q^k) (K q)) →
          (Real.circleAverage K 0 ρ - Real.circleAverage K 0 σ)^(-2:ℤ) = upper j := by
  refine ⟨H,H_meromorphic,unified_recovery.1,?_⟩
  intro j
  obtain ⟨ρ,σ,hp,hl,hu,_,_,hh⟩ := continuation_two_circles j
  exact ⟨ρ,σ,hp,hl,hu,fun K hm hs => hh K hm (germ_from_hasSum hs)⟩

theorem meromorphic_sequence :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop (𝓝 1) ∧
      (∀ j, 0 < R j ∧ R j < 1) ∧
      ∀ K : ℂ → ℂ, MeromorphicOn K (ball 0 1) →
        (∀ᶠ q : ℂ in 𝓝 0, HasSum (fun k : ℕ => data k * q^k) (K q)) →
        ∀ j : ℕ, (Real.circleAverage K 0 (R j) -
          Real.circleAverage K 0 (R (j+1)))^(-2:ℤ) = upper j := by
  obtain ⟨R,hm,ht,h⟩ := radius_sequence
  exact ⟨R,hm,ht,fun j => ⟨(h j).1,(h j).2.1⟩,fun K hk hs j =>
    continuation_root hk (germ_from_hasSum hs) (h j).2.2 (h (j+1)).2.2⟩

#print axioms H_meromorphic
#print axioms germ_from_hasSum
#print axioms canonical_mean
#print axioms radius_sequence
#print axioms meromorphic_recovery
#print axioms meromorphic_sequence
end SuperZeta.UnitGrid31
