import Unified31

noncomputable section
namespace SuperZeta.UnitGrid31
open MellinFilter31 QuartetShiftContinuation Filter
open scoped Topology

theorem real_part_growth :
    Tendsto (fun j : ℕ => 3*(upper j).re) atTop atTop := by
  refine tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro j
  have he : QuartetRadius.level (UnitSpectrum.levelHeight j) =
      2*Real.pi*((j+1:ℕ):ℝ) := by simpa using (UnitSpectrum.levelHeight_spec j).2
  have hx : ((j+1:ℕ):ℝ) ≤ (upper j).re := RootBounds.x_lower (Nat.succ_pos j) he
  push_cast at hx
  linarith [upper_re_pos j]

theorem slope_limit :
    Tendsto (fun j : ℕ => (upper j).im / (upper j).re) atTop (𝓝 0) := by
  have hlog := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp real_part_growth).const_mul (3:ℝ)
  rw [mul_zero] at hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) hlog ?_ ?_
  · exact Eventually.of_forall fun j =>
      div_nonneg (UnitSpectrum.levelHeight_spec j).1.le (upper_re_pos j).le
  · filter_upwards [eventually_ge_atTop 1] with j hj
    have he : QuartetRadius.level (UnitSpectrum.levelHeight j) =
        2*Real.pi*((j+1:ℕ):ℝ) := by simpa using (UnitSpectrum.levelHeight_spec j).2
    have hu : (upper j).im ≤ Real.log (3*(upper j).re) :=
      QuartetShiftBounds.height_le_log (by omega) (UnitSpectrum.levelHeight_spec j).1 he
    change (upper j).im / (upper j).re ≤ 3*(Real.log (3*(upper j).re)/(3*(upper j).re))
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right hu (upper_re_pos j).le

theorem angle_limit :
    Tendsto (fun j : ℕ => (upper j).arg) atTop (𝓝 0) := by
  have h := Real.continuous_arctan.continuousAt.tendsto.comp slope_limit
  rw [Real.arctan_zero] at h
  apply h.congr'
  filter_upwards [] with j
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (upper_re_pos j)))
  change Real.arctan ((upper j).im / (upper j).re) = _
  rw [← Complex.tan_arg,Real.arctan_tan (by linarith [h.1]) h.2]

theorem modulus_limit :
    Tendsto (fun j : ℕ => ‖node 1 j‖) atTop (𝓝 1) := by
  simp_rw [node_norm,mul_one]
  simpa using (angle_limit.const_mul (2:ℝ)).rexp

theorem H_local {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ r : ℕ, ‖q‖ * ‖node 1 r‖ < 1 ∧ H =ᶠ[𝓝 q] G r := by
  have hh := modulus_limit.const_mul ‖q‖
  rw [mul_one] at hh
  obtain ⟨r,h⟩ := (hh.eventually (gt_mem_nhds hq)).exists
  exact ⟨r,h,H_germ h⟩

end SuperZeta.UnitGrid31

#print axioms SuperZeta.UnitGrid31.real_part_growth
#print axioms SuperZeta.UnitGrid31.slope_limit
#print axioms SuperZeta.UnitGrid31.angle_limit
#print axioms SuperZeta.UnitGrid31.modulus_limit
#print axioms SuperZeta.UnitGrid31.H_local
