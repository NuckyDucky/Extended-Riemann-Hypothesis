import Observed31

noncomputable section
namespace SuperZeta.UnitGrid31
open MellinFilter31 QuartetShiftContinuation Filter
open scoped Topology Classical

def H (q : ℂ) : ℂ :=
  if h : ∃ r : ℕ, ‖q‖ * ‖node 1 r‖ < 1 then G (Nat.find h) q else 0

def observedH (e : ℕ → ℂ) (q : ℂ) := H q + ∑' k, e k * q^k

theorem H_eq_G {r : ℕ} {q : ℂ} (h : ‖q‖ * ‖node 1 r‖ < 1) :
    H q = G r q := by
  have he : ∃ s : ℕ, ‖q‖ * ‖node 1 s‖ < 1 := ⟨r,h⟩
  rw [H,dif_pos he]
  exact (G_coherent (Nat.find_min' he h) (Nat.find_spec he)).symm

theorem H_germ {r : ℕ} {q : ℂ} (h : ‖q‖ * ‖node 1 r‖ < 1) :
    H =ᶠ[𝓝 q] G r := by
  have hc : Continuous (fun z : ℂ => ‖z‖ * ‖node 1 r‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with z hz
  exact H_eq_G hz

theorem H_origin {q : ℂ} (hq : ‖q‖ * ‖node 1 0‖ < 1) :
    HasSum (fun k : ℕ => data k * q^k) (H q) := by
  rw [H_eq_G hq,G_origin]
  have he : rest 0 = data := by
    funext k
    simp [rest,data,sample,MellinRootPeeling.residual]
  have hs : Summable (fun k : ℕ => rest 0 k * q^k) := (rest_absolute 0 hq).of_norm
  rw [he] at hs
  exact hs.hasSum

theorem H_mean {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    Real.circleAverage H 0 ρ = Real.circleAverage (G r) 0 ρ := by
  apply Real.circleAverage_congr_sphere
  intro q hq
  rw [Metric.mem_sphere,dist_zero_right,abs_of_pos h.1] at hq
  exact H_eq_G (by rw [hq]; exact h.2.2)

theorem observedH_mean (e : ℕ → ℂ) {r : ℕ} {ρ : ℝ} (h : Annulus r ρ) :
    Real.circleAverage (observedH e) 0 ρ = Real.circleAverage (observedG e r) 0 ρ := by
  apply Real.circleAverage_congr_sphere
  intro q hq
  rw [Metric.mem_sphere,dist_zero_right,abs_of_pos h.1] at hq
  have he : H q = G r q := H_eq_G (by rw [hq]; exact h.2.2)
  simp only [observedH,observedG,he]

theorem unified_recovery :
    (∀ᶠ q : ℂ in 𝓝 0, HasSum (fun k : ℕ => data k * q^k) (H q)) ∧
    (∀ r : ℕ, ∀ q : ℂ, ‖q‖ * ‖node 1 r‖ < 1 → H q = G r q) ∧
    (∀ j : ℕ, ∃ ρ σ : ℝ, 0 < ρ ∧ ρ < σ ∧ Annulus j ρ ∧ Annulus (j+1) σ ∧
      (Real.circleAverage H 0 ρ - Real.circleAverage H 0 σ)^(-2:ℤ) = upper j ∧
      ∀ e : ℕ → ℂ, Summable (fun k => ‖e k‖ * σ^k) →
        (Real.circleAverage (observedH e) 0 ρ -
          Real.circleAverage (observedH e) 0 σ)^(-2:ℤ) = upper j) := by
  refine ⟨?_,fun _ _ h => H_eq_G h,?_⟩
  · have hc : Continuous (fun z : ℂ => ‖z‖ * ‖node 1 0‖) := by fun_prop
    have hz : ‖(0:ℂ)‖ * ‖node 1 0‖ < 1 := by simp
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with q hq
    exact H_origin hq
  · intro j
    obtain ⟨ρ,σ,hρ,hlt,h,g,hr⟩ := two_circles j
    refine ⟨ρ,σ,hρ,hlt,h,g,?_,?_⟩
    · rw [H_mean h,H_mean g]
      exact hr
    · intro e he
      rw [observedH_mean e h,observedH_mean e g]
      exact observed_root h g e he

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.H_eq_G
#print axioms SuperZeta.UnitGrid31.H_germ
#print axioms SuperZeta.UnitGrid31.H_origin
#print axioms SuperZeta.UnitGrid31.H_mean
#print axioms SuperZeta.UnitGrid31.observedH_mean
#print axioms SuperZeta.UnitGrid31.unified_recovery
