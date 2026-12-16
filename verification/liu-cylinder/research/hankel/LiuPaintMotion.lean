import LiuPaintERH
import PairedPaintSlopes

/-! Apply the original two affine paints to the derivative and the value
of the same even truncation. The comparison includes the case of a tie. -/
noncomputable section
namespace FieldTarget.PaintBlock.Motion
open Complex Filter Topology MeasureTheory StripCover AreaReview AreaReview.Scale
open scoped ComplexConjugate

def marginAlong (C : ℝ) (p d : ℂ) : ℝ := ‖d + 2 * (C:ℂ) * p‖ - ‖d‖

theorem residual_sign (p d : ℂ) {C : ℝ} (hc : 0 < C) :
    marginAlong C p d < 0 ↔ (d / p).re < -C := by
  have h := (PaintedDisk.paired_residual_compare (d + (C:ℂ) * p) ((C:ℂ) * p / 2)).1
  rw [show d + (C:ℂ) * p + 2 * ((C:ℂ) * p / 2) = d + 2 * (C:ℂ) * p by ring,
      show d + (C:ℂ) * p - 2 * ((C:ℂ) * p / 2) = d by ring] at h
  have key : ((d + (C:ℂ) * p) * conj ((C:ℂ) * p / 2)).re =
      C / 2 * (d.re * p.re + d.im * p.im + C * normSq p) := by
    rw [show ((C:ℂ) * p / 2) = ((C/2:ℝ):ℂ) * p by push_cast; ring]
    simp only [mul_re,mul_im,add_re,add_im,conj_re,conj_im,ofReal_re,ofReal_im,normSq_apply]
    ring
  have neg (x : ℝ) : C/2*x < 0 ↔ x < 0 := by
    have hneg : C/2*x < C/2*0 ↔ x < 0 := mul_lt_mul_iff_right₀ (half_pos hc)
    simpa using hneg
  rw [marginAlong, sub_neg, h, key, neg, ← not_le, ← division_free hc.le, not_le]

variable (K : Type) [Field K] [NumberField K]

theorem slope_at {w : ℂ} (hw : w ∈ right) (j : ℕ) :
    slope K j w = (deriv (paired K j) w / paired K j w).re := by
  have hu : w-1/2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have h : 1/2 < w.re := hw.1
    rw [he] at h
    norm_num at h
  unfold AreaReview.Scale.slope
  rw [weighted_eq]
  change (((w-1/2)*deriv (paired K j) w)/((w-1/2)*paired K j w)).re = _
  rw [mul_div_mul_left _ _ hu]

def shorter (n : ℕ) (C : ℝ) (j : ℕ) : Set ℂ :=
  {w ∈ rightBox n | ‖deriv (paired K j) w + 2 * (C:ℂ) * paired K j w‖ <
    ‖deriv (paired K j) w‖}

theorem same_points (n : ℕ) {C : ℝ} (hc : 0 < C) (j : ℕ) :
    misaligned K n C j = shorter K n C j := by
  rw [misaligned_eq K n hc.le]
  ext w
  change (w ∈ rightBox n ∧ slope K j w < -C) ↔ (w ∈ rightBox n ∧ _)
  refine and_congr_right fun hw => ?_
  rw [slope_at K (rightBox_subset hw), ← residual_sign _ _ hc,marginAlong,sub_neg]

theorem statement_iff_shorter :
    _root_.ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L], ∀ N : ℕ, ∃ n ≥ N, ∃ C : ℝ, (N:ℝ)+1 ≤ C ∧
        ∃ᶠ j : ℕ in atTop, volume (shorter L n C j) ≤ ENNReal.ofReal (Real.pi/(16*C^2)) := by
  rw [statement_iff_area]
  refine forall_congr' fun L => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun N => exists_congr fun n => and_congr_right fun _ =>
    exists_congr fun C => and_congr_right fun hc => ?_
  have hc' : 0 < C := lt_of_lt_of_le (by positivity : (0:ℝ) < N+1) hc
  simp only [same_points L n hc']

/-- Use the old left-displacement theorem directly. The cutoff for j
is chosen after the positive displacement t. -/
theorem left_shorter {s : ℂ} {m : ℕ} (hs : s ∈ right) (hm : 0 < m)
    (ho : analyticOrderAt (mixedThetaEntireReading K) s = m) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ j : ℕ in atTop,
      marginAlong C (paired K j (s-t)) (deriv (paired K j) (s-t)) < 0 := by
  have ht : Tendsto (fun t : ℝ => s-(t:ℂ)) (𝓝[>] 0) (𝓝 s) := by
    have h : ContinuousAt (fun t : ℝ => s-(t:ℂ)) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have op : IsOpen right := isOpen_Ioo.preimage continuous_re
  have hr : (0:ℝ) < 1/2/C := by positivity
  filter_upwards [left_order K hs ho (by norm_num : (0:ℝ) < 1/2),
      ht.eventually (op.mem_nhds hs), Ioo_mem_nhdsGT hr] with t h hw htc
  have hh : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have htc' := (lt_div_iff₀ hc).mp htc.2
  filter_upwards [h] with j hj
  rw [residual_sign _ _ hc, ← slope_at K hw]
  apply lt_of_mul_lt_mul_left _ htc.1.le
  linarith only [hh,htc',(abs_lt.mp hj).1]

end FieldTarget.PaintBlock.Motion
end
#print axioms FieldTarget.PaintBlock.Motion.statement_iff_shorter
#print axioms FieldTarget.PaintBlock.Motion.left_shorter
