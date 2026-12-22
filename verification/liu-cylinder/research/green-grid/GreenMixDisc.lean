import GreenMixGerm
import GreenMixFilter

/-! The same positive filter is used at the real and modulated centers.
At either center all poles in the closed disc away from the left endpoint
are removable. The residue at that endpoint may also be zero. -/
noncomputable section
namespace GreenMix
open Complex Filter Set Deduction
open scoped Topology

theorem circle_gap {Z : Set ℂ} (iso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z)
    {z : ℂ} {d : ℝ} (hd : d < z.re) :
    ∃ r : ℝ, d < r ∧ r < z.re ∧ ∀ w ∈ Z, w ∈ Metric.ball z r → w ∈ Metric.closedBall z d := by
  obtain ⟨t,ht,ht'⟩ := exists_between hd
  let F := (Z ∩ Metric.closedBall z t) \ Metric.closedBall z d
  have hf : F.Finite := (landau_finite iso ht').subset Set.sdiff_subset
  rcases F.eq_empty_or_nonempty with he|hne
  · refine ⟨t,ht,ht',fun w hw h => ?_⟩
    by_contra hn
    have hmem : w ∈ F := ⟨⟨hw,Metric.ball_subset_closedBall h⟩,hn⟩
    rw [he] at hmem
    exact hmem.elim
  · obtain ⟨w,hw,hm⟩ := Set.exists_min_image F (fun s => dist s z) hf hne
    exact ⟨dist w z,lt_of_not_ge fun h => hw.2 (Metric.mem_closedBall.mpr h),
      lt_of_le_of_lt (Metric.mem_closedBall.mp hw.1.2) ht',fun s hs h => by
        by_contra hn
        have h' := Metric.mem_ball.mp h
        exact h'.not_ge (hm s ⟨⟨hs,Metric.mem_closedBall.mpr
          (h'.le.trans (Metric.mem_closedBall.mp hw.1.2))⟩,hn⟩)⟩

theorem coeff_limit {g : ℝ → ℝ} {Φ A : ℂ → ℂ} {Z : Set ℂ} (hp : PoleData g Φ Z)
    (ha : Delay A) {z : ℂ} {d : ℝ} (hz : 2 < z.re) (hd : 0 < d) (hd' : d < z.re)
    (kill : ∀ p ∈ Z, p ∈ Metric.closedBall z d → p ≠ z - (d:ℂ) → A p = 0)
    {c : ℂ} (hc : Part (fun s => A s * Φ s) (z - (d:ℂ)) c) :
    Tendsto (fun k : ℕ => (d:ℂ)^(k+1) * cf (fun s => A s * Φ s) z k) atTop (𝓝 c) := by
  let F := fun s => A s * Φ s
  let p := z - (d:ℂ)
  obtain ⟨r,hr,hr',hg⟩ := circle_gap hp.iso hd'
  have he : z - p = (d:ℂ) := sub_sub_cancel z _
  have hne : p ≠ z := by
    intro h
    rw [h,sub_self] at he
    exact (ofReal_ne_zero.mpr hd.ne') he.symm
  have hm : p ∈ Metric.ball z r := by
    rw [Metric.mem_ball,dist_comm,dist_eq_norm,he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact hr
  have hdiff : DifferentiableOn ℂ (patch F) (Metric.ball z r \ {p}) := by
    rintro s ⟨hs,hn⟩
    have hpos := landau_window_re_pos hr'.le hs
    have hh : Part F s 0 := by
      by_cases h : s ∈ Z
      · obtain ⟨a,_,_,hd⟩ := hp.pole s h
        have hh := Part.mult (Φ := Φ) (c := a) (p := s) hd (ha.entire.analyticAt s)
        rwa [kill s h (hg s h hs) hn,zero_mul] at hh
      · exact ordinary ((ha.entire.analyticAt s).mul (regular hp hpos h))
    exact hh.fill.differentiableAt.differentiableWithinAt
  obtain ⟨e,hde,her⟩ := exists_between hr
  have he0 := hd.trans hde
  obtain ⟨M,hM⟩ := landau_pole_asym hm hne hdiff (c := c) hc.patched he0 her
  have heq : patch F =ᶠ[𝓝 z] F := patch_eq ((ha.entire.analyticAt z).mul (regular_center hp hz))
  have hlim : Tendsto (fun k : ℕ => d*M*(d/e)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hd.le he0.le)
      ((div_lt_one he0).mpr hde)).const_mul (d*M)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim)
  have hh := hM k
  rw [he,heq.iteratedDeriv_eq k] at hh
  have hn : (d:ℂ)^(k+1) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr hd.ne')
  change ‖(d:ℂ)^(k+1) * cf F z k - c‖ ≤ _
  rw [show (d:ℂ)^(k+1) * cf F z k - c =
      (d:ℂ)^(k+1) * (cf F z k - c/(d:ℂ)^(k+1)) by rw [mul_sub,mul_div_cancel₀ _ hn],
    norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  exact (mul_le_mul_of_nonneg_left hh (pow_pos hd _).le).trans_eq (by rw [div_pow,pow_succ]; ring)

#print axioms coeff_limit
end GreenMix
