import OddRootRecovery

/-!
# Recovering the real root without knowing the common scale

The band reading scales inversely with the coordinates. The factors in
the product are therefore individually invariant. I use a lower bound on
the canonical band mass to remove it from the error as well.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds Real Finset Filter Topology
noncomputable section

theorem sampleMass_scale (X T : ℕ → ℝ) {c : ℝ} (hc : c ≠ 0) (N : ℕ) :
    sampleMass (fun n => c*X n) (fun n => c*T n) N = sampleMass X T N / c := by
  unfold sampleMass
  rw [Finset.sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_pow,mul_pow,← mul_add,pow_two c,mul_assoc c c,
    mul_div_mul_left _ _ hc,div_mul_eq_div_div_swap,mul_div_assoc]

theorem fromData_scale (X T : ℕ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    fromData (fun n => c*X n) (fun n => c*T n) = fromData X T := by
  funext N
  unfold fromData
  rw [sampleMass_scale X T hc]
  dsimp only
  refine prod_congr rfl fun n _ => ?_
  rw [div_right_comm (sampleMass X T N) c,div_div_eq_mul_div,
    mul_comm _ c,mul_div_assoc, mul_pow,mul_pow,mul_pow,← mul_add,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

theorem bandMass_lower {N : ℕ} (hN : 4 ≤ N) : 1/8 ≤ bandMass N := by
  have hn : 0 < N := by omega
  have hx : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by positivity
  have hw := band_weight_ge hn
  have hl : log (42*(N:ℝ)) ≤ 2*N := by
    have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hu := log_le_sub_one_of_pos (by positivity : 0 < (N:ℝ)/2)
    calc
      _ ≤ log ((2:ℝ)^7 * ((N:ℝ)/2)) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity),log_pow]
        push_cast
        linarith
  have hπ : 27 ≤ π^3 := by
    exact le_trans (by norm_num : (27:ℝ) ≤ 3^3)
      (pow_le_pow_left₀ (by norm_num) pi_gt_three.le 3)
  have he : π⁻¹ - bandReading N ≤ 1/9 := by
    apply (band_interval hn).2.trans
    calc
      _ ≤ 3*(2*(N:ℝ))^2 / (4*27*(N:ℝ)^2*1) := by
        have hlog := log_nonneg (by linarith : 1 ≤ 42*(N:ℝ))
        gcongr
      _ = _ := by field_simp; ring
  have hr : 1/4 ≤ π⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le pi_pos pi_lt_four.le
  have hq : 1/8 ≤ bandReading N := by linarith
  change 1/8 ≤ bandMass N / bandWeight N at hq
  exact (show 1/8 ≤ 1/8 * bandWeight N by linarith).trans
    ((le_div_iff₀ (zero_lt_one.trans_le hw)).mp hq)

def scaleFreeTail (N : ℕ) : ℝ :=
  (logHeight N^2 + 2*logHeight N + 2)/(9*(N:ℝ)) +
    log (42*(N:ℝ))^2 / (18*(N:ℝ)*(1/8))

theorem scaleFreeTail_zero : Tendsto scaleFreeTail atTop (𝓝 0) := by
  have h := rootTail_zero.add ((rootTail_zero.mul mass_limit).mul_const 8)
  simp only [zero_mul,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards with N
    have h₀ : 0 ≤ logHeight N^2 + 2*logHeight N + 2 := by
      nlinarith [sq_nonneg (logHeight N + 1)]
    unfold scaleFreeTail
    positivity
  · filter_upwards [eventually_gt_atTop 0] with N hn
    have hb := mass_pos hn
    have hp : 0 < (N:ℝ) := by exact_mod_cast hn
    have h₀ : 0 ≤ logHeight N^2 + 2*logHeight N + 2 := by
      nlinarith [sq_nonneg (logHeight N + 1)]
    simp only [scaleFreeTail,rootTail]
    rw [add_mul,add_mul,show log (42*(N:ℝ))^2 / (18*(N:ℝ)*bandMass N) * bandMass N * 8 =
        log (42*(N:ℝ))^2 / (18*(N:ℝ)*(1/8)) by field_simp]
    linarith only [show 0 ≤ (logHeight N^2 + 2*logHeight N + 2)/(9*(N:ℝ))*bandMass N*8
      by positivity, show 0 ≤ log (42*(N:ℝ))^2 / (18*(N:ℝ)*bandMass N) by positivity]

theorem scale_free_recovery (X T : ℕ → ℝ)
    (h : ∃ (c : ℝ) (X₀ T₀ : ℕ → ℝ), c ≠ 0 ∧ OrderedData X₀ T₀ ∧
      X = (fun n => c*X₀ n) ∧ T = (fun n => c*T₀ n)) :
    Tendsto (fromData X T) atTop (𝓝 dottie) ∧
    Tendsto scaleFreeTail atTop (𝓝 0) ∧
    ∀ N : ℕ, 4 ≤ N →
      (0 ≤ log (fromData X T N / dottie) ∧ log (fromData X T N / dottie) ≤ scaleFreeTail N) ∧
      fromData X T N / exp (scaleFreeTail N) ≤ dottie ∧ dottie ≤ fromData X T N := by
  obtain ⟨c,X₀,T₀,hc,ho,rfl,rfl⟩ := h
  rw [fromData_scale X₀ T₀ hc]
  obtain ⟨rfl,rfl⟩ := data_unique ho
  refine ⟨fromRoots_limit,scaleFreeTail_zero,fun N hN => ?_⟩
  have hb := bandMass_lower hN
  have he : rootTail N ≤ scaleFreeTail N := by
    unfold rootTail scaleFreeTail
    have hn : 0 < N := by omega
    gcongr
  have hl := fromRoots_log hN
  have hu := fromRoots_bounds hN
  have hp := dottie_spec.1.1.trans_le hu.2
  exact ⟨⟨hl.1,hl.2.trans he⟩,
    (div_le_div_of_nonneg_left hp.le (exp_pos _) (exp_le_exp.mpr he)).trans hu.1,hu.2⟩

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.sampleMass_scale
#print axioms SuperZeta.RelativeSeries.fromData_scale
#print axioms SuperZeta.RelativeSeries.bandMass_lower
#print axioms SuperZeta.RelativeSeries.scaleFreeTail_zero
#print axioms SuperZeta.RelativeSeries.scale_free_recovery
