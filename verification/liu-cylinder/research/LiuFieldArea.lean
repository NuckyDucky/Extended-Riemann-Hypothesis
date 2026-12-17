import DedekindMixedThetaSignedRings
import StripCover
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Review of the geometric question. A single zero makes a disk of
sublevel area comparable to the square of the threshold. This uses
the actual mixed-theta reading on the open right half of the strip. -/
noncomputable section
namespace FieldTarget.AreaReview
open Complex Set MeasureTheory Filter Topology ArtinPrimitiveRootsConjecture
open scoped ComplexConjugate

def right : Set ℂ := Complex.re ⁻¹' Ioo (1/2:ℝ) 1

def low (F : ℂ → ℂ) (B : Set ℂ) (ε : ℝ) := {s ∈ B | ‖F s‖ < ε}

def Thin (F : ℂ → ℂ) : Prop :=
  ∀ B : Set ℂ, IsCompact B → B ⊆ right →
    ∀ η r : ℝ, 0 < η → 0 < r → ∃ ε : ℝ, 0 < ε ∧ ε < r ∧
      volume (low F B ε) < ENNReal.ofReal (η * ε^2)

theorem zero_area {F : ℂ → ℂ} {z : ℂ} (hz : z ∈ right)
    (hf : DifferentiableAt ℂ F z) (hzero : F z = 0) :
    ∃ B : Set ℂ, IsCompact B ∧ B ⊆ right ∧
      ∃ η r : ℝ, 0 < η ∧ 0 < r ∧ ∀ ε : ℝ, 0 < ε → ε < r →
        ENNReal.ofReal (η * ε^2) ≤ volume (low F B ε) := by
  obtain ⟨C,hC,h⟩ := hf.isBigO_sub.exists_pos
  have hh : ∀ᶠ w in 𝓝 z, ‖F w‖ ≤ C*‖w-z‖ := by
    simpa [hzero] using h.bound
  have ho : IsOpen right := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds hz) hh)
  refine ⟨Metric.closedBall z R, isCompact_closedBall _ _, fun w hw => (hsub hw).1,
    Real.pi/C^2, R*C, by positivity, by positivity, ?_⟩
  intro ε he hr
  have hb : Metric.ball z (ε/C) ⊆ low F (Metric.closedBall z R) ε := by
    intro w hw
    have h1 := Metric.mem_ball.mp hw
    have h2 := Metric.mem_closedBall.mpr (h1.trans ((div_lt_iff₀ hC).mpr hr)).le
    refine ⟨h2,lt_of_le_of_lt (hsub h2).2 ?_⟩
    rw [← dist_eq_norm,mul_comm]
    exact (lt_div_iff₀ hC).mp h1
  refine le_trans ?_ (measure_mono hb)
  rw [Complex.volume_ball,show Real.pi / C^2 * ε^2 = (ε/C)^2 * Real.pi by ring,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem thin_iff {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F right) :
    Thin F ↔ ∀ z ∈ right, F z ≠ 0 := by
  constructor
  · intro h z hz hz0
    have ho : IsOpen right := isOpen_Ioo.preimage Complex.continuous_re
    obtain ⟨B,hB,hi,η,r,hη,hr,he⟩ :=
      zero_area hz (hf.differentiableAt (ho.mem_nhds hz)) hz0
    obtain ⟨ε,h1,h2,h3⟩ := h B hB hi η r hη hr
    exact h3.not_ge (he ε h1 h2)
  · intro h B hc hi η r hη hr
    have bound : ∃ t : ℝ, 0 < t ∧ ∀ z ∈ B, t ≤ ‖F z‖ := by
      by_cases hn : B.Nonempty
      · obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hn (hf.continuousOn.mono hi).norm
        exact ⟨‖F z‖,norm_pos_iff.mpr (h z (hi hz)),fun s hs => hm hs⟩
      · exact ⟨1,by norm_num,fun s hs => (hn ⟨s,hs⟩).elim⟩
    obtain ⟨t,ht,hb⟩ := bound
    let ε := min t (r/2)
    have he : 0 < ε := lt_min ht (by positivity)
    refine ⟨ε,he,(min_le_right _ _).trans_lt (by linarith),?_⟩
    have empty : low F B ε = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz => hz.2.not_ge ((min_le_left _ _).trans (hb z hz.1))
    rw [empty,measure_empty]
    exact ENNReal.ofReal_pos.mpr (by positivity)

theorem field_iff (K : Type) [Field K] [NumberField K] :
    DedekindZetaRH K ↔ Thin (mixedThetaSignedReading K) := by
  have hr {s : ℂ} (hs : s ∈ right) : 0 < s.re ∧ s.re < 1 :=
    ⟨lt_trans (by norm_num : (0:ℝ) < 1/2) hs.1,hs.2⟩
  rw [thin_iff ((mixedThetaSignedReading_differentiableOn K).mono (fun _ hs => hr hs)),
    dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind K)]
  constructor
  · intro hz s hs h0
    have zero := (mixedThetaSignedReading_zero_iff K s (hr hs).1 hs.2).mp h0
    exact hs.1.ne' (hz s (hr hs).1 hs.2 zero)
  · intro hn s hl hu hz
    have ex (w : ℂ) (h : 1/2 < w.re) (h' : w.re < 1) : mixedThetaContinuation K w ≠ 0 :=
      fun hw => hn w ⟨h,h'⟩ ((mixedThetaSignedReading_zero_iff K w (by linarith) h').mpr hw)
    rcases lt_trichotomy s.re (1/2) with h|h|h
    · have h1 : 1/2 < (1-conj s).re := by simp; linarith
      have h2 : (1-conj s).re < 1 := by simp; linarith
      exact (ex _ h1 h2 (mixedThetaContinuation_reflects K s hl hu hz)).elim
    · exact h
    · exact (ex s h hu hz).elim

/-- A single scale per box is enough. B includes the r-neighbourhood
of the inner box A. Oscillation is tested before taking absolute values. -/
theorem margin_of_area {F : ℂ → ℂ} {A B : Set ℂ} {r ε : ℝ} (hr : 0 < r)
    (buffer : ∀ z ∈ A, Metric.ball z r ⊆ B)
    (osc : ∀ z ∈ A, ∀ w ∈ Metric.ball z r, ‖F w - F z‖ ≤ ε)
    (area : volume (low F B (2*ε)) < ENNReal.ofReal (Real.pi * r^2)) :
    ∀ z ∈ A, ε ≤ ‖F z‖ := by
  intro z hz
  by_contra! h
  have ball : Metric.ball z r ⊆ low F B (2*ε) := by
    intro w hw
    refine ⟨buffer z hz hw,?_⟩
    have he : ‖F w‖ ≤ ‖F w - F z‖ + ‖F z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (F w - F z) (F z)
    linarith [osc z hz w hw]
  apply area.not_ge
  refine le_trans ?_ (measure_mono ball)
  rw [Complex.volume_ball,mul_comm Real.pi,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hr.le,← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]

def Buffered (F : ℂ → ℂ) : Prop :=
  ∀ n : ℕ, ∃ (B : Set ℂ) (r ε : ℝ), 0 < r ∧ 0 < ε ∧
    (∀ z ∈ StripCover.rightBox n, Metric.ball z r ⊆ B) ∧
    (∀ z ∈ StripCover.rightBox n, ∀ w ∈ Metric.ball z r, ‖F w - F z‖ ≤ ε) ∧
    volume (low F B (2*ε)) < ENNReal.ofReal (Real.pi * r^2)

theorem field_of_areas (K : Type) [Field K] [NumberField K]
    (h : Buffered (mixedThetaSignedReading K)) : DedekindZetaRH K := by
  rw [field_iff,thin_iff ((mixedThetaSignedReading_differentiableOn K).mono
    (fun s (hs : s ∈ right) => show 0 < s.re ∧ s.re < 1 from
      ⟨lt_trans (by norm_num : (0:ℝ) < 1/2) hs.1,hs.2⟩))]
  intro z hz he
  obtain ⟨n,hn⟩ := StripCover.rightBox_exhaustion z hz.1 hz.2
  obtain ⟨B,r,ε,hr,hε,buf,osc,vol⟩ := h n
  have lower := margin_of_area hr buf osc vol z hn
  rw [he,norm_zero] at lower
  exact hε.not_ge lower

end FieldTarget.AreaReview
end
#print axioms FieldTarget.AreaReview.zero_area
#print axioms FieldTarget.AreaReview.thin_iff
#print axioms FieldTarget.AreaReview.field_iff
#print axioms FieldTarget.AreaReview.margin_of_area
#print axioms FieldTarget.AreaReview.field_of_areas
