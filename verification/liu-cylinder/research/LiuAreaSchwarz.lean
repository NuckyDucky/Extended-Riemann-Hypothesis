import LiuFieldArea
import Mathlib.Analysis.Complex.Schwarz

/-! One relative threshold on each of the original right boxes.
Schwarz's lemma at a possible zero gives the radius without a derivative
estimate. The comparison is against an upper bound on the next box. -/

noncomputable section
namespace FieldTarget.AreaReview

open Complex Set MeasureTheory StripCover ArtinPrimitiveRootsConjecture

/-- The horizontal inset between two successive boxes, capped by the
vertical inset. This also works for the height-zero initial box. -/
def room (n : ℕ) : ℝ := min 1 (margin n - margin (n+1))

theorem room_pos (n : ℕ) : 0 < room n := by
  refine lt_min one_pos (sub_pos.mpr ?_)
  unfold margin
  exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)

theorem next_box {n : ℕ} {z : ℂ} (hz : z ∈ rightBox n) :
    Metric.ball z (room n) ⊆ rightBox (n+1) := by
  intro w hw
  have h : ‖w-z‖ < room n := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
  have hx := abs_lt.mp ((abs_re_le_norm (w-z)).trans_lt (h.trans_le (min_le_right _ _)))
  have hy := abs_lt.mp ((abs_im_le_norm (w-z)).trans_lt (h.trans_le (min_le_left _ _)))
  rw [sub_re] at hx
  rw [sub_im] at hy
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := mem_reProdIm.mp hz
  apply mem_reProdIm.mpr
  simp only [mem_Icc, Nat.cast_add, Nat.cast_one]
  constructor <;> constructor <;> linarith

theorem box_upper {F : ℂ → ℂ} (hf : ContinuousOn F right) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ rightBox n, ‖F z‖ ≤ M := by
  have hc : IsCompact (rightBox n) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C,h⟩ := hc.exists_bound_of_continuousOn (hf.mono (fun _ hz => rightBox_subset hz))
  exact ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _),
    fun z hz => (h z hz).trans (le_max_right _ _)⟩

/-- At a zero the Schwarz estimate uses M. At a general point the
corresponding oscillation estimate uses 2M. -/
theorem schwarz_low {F : ℂ → ℂ} {B : Set ℂ} {z : ℂ} {R M t : ℝ}
    (hf : DifferentiableOn ℂ F B) (hR : 0 < R) (hM : 0 < M) (ht : t ≤ 1)
    (inside : Metric.ball z R ⊆ B) (upper : ∀ w ∈ B, ‖F w‖ ≤ M) (hz : F z = 0) :
    Metric.ball z (t*R) ⊆ low F B (t*M) := by
  intro w hw
  have hw' : w ∈ Metric.ball z R :=
    Metric.ball_subset_ball (mul_le_of_le_one_left hR.le ht) hw
  have hm : MapsTo F (Metric.ball z R) (Metric.closedBall (F z) M) := by
    rw [hz]
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact upper x (inside hx)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hf.mono inside) hm hw'
  rw [hz, dist_zero_right] at h
  refine ⟨inside hw', h.trans_lt ?_⟩
  calc
    _ < M/R * (t*R) := mul_lt_mul_of_pos_left (Metric.mem_ball.mp hw) (by positivity)
    _ = t*M := by field_simp

theorem zero_forces_box_area {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F right)
    {n : ℕ} {z : ℂ} (hz : z ∈ rightBox n) (hzero : F z = 0)
    {M t : ℝ} (hM : 0 < M) (upper : ∀ w ∈ rightBox (n+1), ‖F w‖ ≤ M)
    (ht : 0 < t) (ht' : t ≤ 1) :
    ENNReal.ofReal (Real.pi * (t * room n)^2) ≤ volume (low F (rightBox (n+1)) (t*M)) := by
  have hr := room_pos n
  have hd : DifferentiableOn ℂ F (rightBox (n+1)) :=
    hf.mono (fun _ hw => rightBox_subset hw)
  refine le_trans ?_ (measure_mono (schwarz_low hd hr hM ht' (next_box hz) upper hzero))
  rw [Complex.volume_ball, mul_comm Real.pi, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-- One choice of relative threshold per box suffices. The positive
upper bound can be chosen before any sublevel sets are examined. -/
def BoxAreas (F : ℂ → ℂ) : Prop :=
  ∀ n : ℕ, ∀ M : ℝ, 0 < M → (∀ w ∈ rightBox (n+1), ‖F w‖ ≤ M) →
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      volume (low F (rightBox (n+1)) (t*M)) < ENNReal.ofReal (Real.pi * (t*room n)^2)

theorem boxAreas_iff {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F right) :
    BoxAreas F ↔ Thin F := by
  rw [thin_iff hf]
  constructor
  · intro h z hz hzero
    obtain ⟨n,hn⟩ := rightBox_exhaustion z hz.1 hz.2
    obtain ⟨M,hM,hu⟩ := box_upper hf.continuousOn (n+1)
    obtain ⟨t,ht,ht',ha⟩ := h n M hM hu
    exact ha.not_ge (zero_forces_box_area hf hn hzero hM hu ht ht')
  · intro h n M hM _
    have hc : IsCompact (rightBox (n+1)) := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨b,hb,hb'⟩ := hc.exists_forall_le'
      (hf.continuousOn.mono (fun _ hw => rightBox_subset hw)).norm
      (fun w hw => norm_pos_iff.mpr (h w (rightBox_subset hw)))
    let t := min 1 (b/M)
    have ht : 0 < t := lt_min one_pos (by positivity)
    refine ⟨t, ht, min_le_left _ _, ?_⟩
    have empty : low F (rightBox (n+1)) (t*M) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun z hz => hz.2.not_ge ?_
      exact ((le_div_iff₀ hM).mp (min_le_right 1 (b/M))).trans (hb' z hz.1)
    rw [empty, measure_empty]
    have := room_pos n
    exact ENNReal.ofReal_pos.mpr (by positivity)

theorem reading_diff (K : Type) [Field K] [NumberField K] :
    DifferentiableOn ℂ (mixedThetaSignedReading K) right :=
  (mixedThetaSignedReading_differentiableOn K).mono
    (fun _ hs => ⟨lt_trans (by norm_num : (0:ℝ) < 1/2) hs.1, hs.2⟩)

theorem field_boxAreas_iff (K : Type) [Field K] [NumberField K] :
    DedekindZetaRH K ↔ BoxAreas (mixedThetaSignedReading K) := by
  rw [boxAreas_iff (reading_diff K), field_iff]

end FieldTarget.AreaReview
end
