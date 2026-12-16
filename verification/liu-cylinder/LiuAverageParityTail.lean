import LiuAverageParityGrid

/-! Centering the unseen parity bits around one half gives a disk
containing the transform. The disk uses just the finite prefix. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Topology Finset MeasureTheory

def parityCenter (w : ℂ) (a : ℝ) :=
  2 * w * (∫ x in 0..a, parityIntegrand w x) + Complex.exp (-w * a)

def parityRadius (w : ℂ) (a : ℝ) :=
  ‖w‖ * (Real.exp (-w.re * a) / w.re)

theorem parity_centered_norm (x : ℝ) : ‖2 * parityStep x - 1‖ = 1 := by
  have h : ⌊Real.exp x⌋₊ % 2 = 0 ∨ ⌊Real.exp x⌋₊ % 2 = 1 := by omega
  unfold parityStep
  rcases h with h|h <;> rw [h] <;> norm_num

theorem parity_disk {w : ℂ} (hw : 0 < w.re) {a : ℝ} (ha : 0 ≤ a) :
    ‖2 * w * parityIntegral w - parityCenter w a‖ ≤ parityRadius w a := by
  have hn : w ≠ 0 := by intro he; simp [he] at hw
  have hi : IntegrableOn (parityIntegrand w) (Set.Ioi a) :=
    (parityIntegrable hw).mono_set (Set.Ioi_subset_Ioi ha)
  have h₀ : (-w).re < 0 := by simpa
  have he := integrableOn_exp_mul_complex_Ioi h₀ a
  have h :
      ‖∫ x in Set.Ioi a, 2 * parityIntegrand w x - Complex.exp (-w*x)‖ ≤
        Real.exp (-w.re * a) / w.re := by
    apply le_trans (norm_integral_le_of_norm_le (integrableOn_exp_mul_Ioi
      (neg_neg_of_pos hw) a) ?_)
    · rw [integral_exp_mul_Ioi (neg_neg_of_pos hw), neg_div_neg_eq]
    · filter_upwards with x
      rw [parityIntegrand,mul_left_comm,← mul_sub_one,norm_mul,parity_centered_norm,
        mul_one,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero]
  rw [integral_sub (hi.const_mul (2:ℂ)) he,integral_const_mul,
    integral_exp_mul_complex_Ioi h₀,neg_div_neg_eq] at h
  rw [parityIntegral,← intervalIntegral.integral_interval_add_Ioi (parityIntegrable hw) hi,
    parityCenter,parityRadius]
  convert mul_le_mul_of_nonneg_left h (norm_nonneg w) using 1
  rw [← norm_mul]
  congr 1
  field_simp
  ring

theorem parity_first {w : ℂ} (h : 0 < w.re) :
    parityCenter w (parityCut 1) = 2 - Complex.exp (-w * parityCut 1) := by
  have hw : w ≠ 0 := by intro he; simp [he] at h
  have he := parity_single h 0
  rw [parityCut_zero] at he
  rw [parityCenter,he]
  norm_num
  field_simp
  ring

theorem parity_cut_one : parityCut 1 = Real.log 2 := by norm_num [parityCut]

theorem parity_integral_low {w : ℂ} (hw : 1/2 ≤ w.re) (ht : |w.im| ≤ 3/4) :
    parityIntegral w ≠ 0 := by
  have hp : 0 < w.re := by linarith
  have hb : Real.exp (-w.re * parityCut 1) ≤ 71/100 := by
    rw [parity_cut_one]
    have h1 := Real.log_pos (by norm_num : (1:ℝ)<2)
    apply le_trans (Real.exp_le_exp.mpr
      (show -w.re * Real.log 2 ≤ -(Real.log 2/2) by nlinarith))
    rw [Real.exp_neg,Real.exp_half,Real.exp_log (by norm_num)]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have hn : ‖w‖ ≤ 181/100 * w.re := by
    have he := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at he
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    have h₁ : w.im^2 ≤ 9/16 := by nlinarith
    nlinarith [norm_nonneg w]
  have hr : parityRadius w (parityCut 1) ≤ (181/100)*(71/100) := by
    unfold parityRadius
    calc
      _ ≤ (181/100 * w.re) * ((71/100) / w.re) :=
        mul_le_mul hn (div_le_div_of_nonneg_right hb hp.le) (by positivity) (by positivity)
      _ = _ := by field_simp
  have he : ‖Complex.exp (-w * parityCut 1)‖ ≤ 71/100 := by
    simpa only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero] using hb
  intro h
  have hc := (parity_disk hp (parityCut_nonneg 1)).trans hr
  rw [h,mul_zero,zero_sub,norm_neg,parity_first hp] at hc
  have h2 := norm_sub_norm_le (2:ℂ) (Complex.exp (-w * parityCut 1))
  norm_num at h2
  simp only [neg_mul] at he hc
  linarith

theorem parity_center_even {w : ℂ} (hw : 0 < w.re) (N : ℕ) :
    parityCenter w (parityCut (2*N)) =
      2 * (∑ n ∈ range N, parityPair w n) + Complex.exp (-w * parityCut (2*N)) := by
  rw [parityCenter,parity_prefix hw,mul_assoc]

theorem parity_radius_zero {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => parityRadius w (parityCut (2*N))) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => parityCut (2*n)) atTop atTop := by
    apply Real.tendsto_log_atTop.comp
      (f := fun n : ℕ => ((2*n : ℕ):ℝ) + 1)
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hl := Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hw) he)
  simpa [parityRadius,Function.comp_def] using ((hl.div_const w.re).const_mul ‖w‖)

theorem parity_finite_iff {w : ℂ} (hw : 0 < w.re) :
    parityIntegral w ≠ 0 ↔
      ∃ N : ℕ, parityRadius w (parityCut (2*N)) < ‖parityCenter w (parityCut (2*N))‖ := by
  constructor
  · intro hi
    have hn : 0 < ‖2*w*parityIntegral w‖ :=
      norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
        (by intro he; simp [he] at hw)) hi)
    obtain ⟨N,hN⟩ := ((parity_radius_zero hw).eventually
      (gt_mem_nhds (half_pos hn))).exists
    have h := parity_disk hw (parityCut_nonneg (2*N))
    have he := norm_sub_norm_le (2*w*parityIntegral w) (parityCenter w (parityCut (2*N)))
    change parityRadius w (parityCut (2*N)) < ‖2*w*parityIntegral w‖/2 at hN
    refine ⟨N,?_⟩
    linarith only [hN,h,he]
  · rintro ⟨N,hN⟩ h
    have he := parity_disk hw (parityCut_nonneg (2*N))
    rw [h,mul_zero,zero_sub,norm_neg] at he
    exact (not_lt.mpr he) hN

end FieldTarget.LiuAverage
end

#print axioms FieldTarget.LiuAverage.parity_disk
#print axioms FieldTarget.LiuAverage.parity_first
#print axioms FieldTarget.LiuAverage.parity_integral_low
#print axioms FieldTarget.LiuAverage.parity_finite_iff
