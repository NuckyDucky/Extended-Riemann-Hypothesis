import LiuTurnCylinder

/-! Count only contractions which have already turned back toward their
starting length. At every putative zero an entire crescent is forced. -/
noncomputable section
namespace FieldTarget.PaintBlock.Motion.Turn
open Complex Set MeasureTheory Filter Topology StripCover ArtinPrimitiveRootsConjecture
open AreaReview AreaReview.Scale

variable (K : Type) [Field K] [NumberField K]

theorem forced_recovery {s : ℂ} {m : ℕ} (hs : s ∈ right) (hm : 0 < m)
    (ho : analyticOrderAt (mixedThetaEntireReading K) s = m) :
    ∃ N : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ n ≥ N, ∀ C > A, ∀ᶠ j in atTop,
      ENNReal.ofReal (Real.pi/(16*C^2)) < volume (recovering K n C j) := by
  obtain ⟨M,hM,hpole⟩ :=
    split_pole ((mixedThetaEntireReading_differentiable K).analyticAt s) ho
  obtain ⟨ε,hε,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show right ∈ 𝓝 s from (isOpen_Ioo.preimage continuous_re : IsOpen right).mem_nhds hs)
  obtain ⟨N,hN⟩ := captures (isCompact_closedBall s ε) hball
  obtain ⟨d,hd,hloc⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hpole.and (near_order K ho)))
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmin := lt_min hε hd
  refine ⟨N,max (m / min ε d) (9*M),(div_pos hm' hmin).trans_le (le_max_left _ _),?_⟩
  intro n hn C hC
  obtain ⟨hca,hcb⟩ := max_lt_iff.mp hC
  have hc := (div_pos hm' hmin).trans hca
  let R := (m:ℝ)/(2*(10*C/9))
  let r := (m:ℝ)/(2*(5*C/3))
  have hR : 0 < R := by unfold R; positivity
  have hr : 0 < r := by unfold r; positivity
  have hrr : 2*R < min ε d := by
    have he : 2*R = (m:ℝ)/(10*C/9) := by unfold R; field_simp
    rw [he,div_lt_iff₀ (by positivity)]
    nlinarith only [(div_lt_iff₀ hmin).mp hca,mul_pos hmin hc]
  let outer := Metric.ball (s-(R:ℂ)) R
  let inner := Metric.ball (s-(r:ℂ)) r
  have hi : ∀ w ∈ outer \ inner, ∀ᶠ j in atTop, w ∈ recovering K n C j := by
    intro w hw
    obtain ⟨hne,hw'⟩ := disk_inside hR hw.1
    have hw'' := hw'.trans hrr
    have hb : w ∈ Metric.closedBall s ε :=
      Metric.mem_closedBall.mpr (hw''.le.trans (min_le_left _ _))
    obtain ⟨hpart,hz⟩ := hloc (hw''.trans_le (min_le_right _ _)) hne
    have hp := (pole_disk hm' (by positivity : 0 < 10*C/9) s w).mpr hw.1
    have hq := not_lt.mp (mt (pole_disk hm' (by positivity : 0 < 5*C/3) s w).mp hw.2)
    rw [ofReal_natCast] at hp hq
    have hl : -2*C < (logDeriv (mixedThetaEntireReading K) w).re := by
      linarith only [hq,hcb,hc,(abs_lt.mp hpart).1]
    have hu : (logDeriv (mixedThetaEntireReading K) w).re < -C := by
      linarith only [hp,hcb,(abs_lt.mp hpart).2]
    filter_upwards [(slope_limit K (hball hb) hz).eventually (Ioo_mem_nhds hl hu)] with j hj
    exact (recovering_iff K n hc j w).mpr ⟨hN n hn hb,hj⟩
  by_contra hbad
  have hfreq : ∃ᶠ j in atTop,
      volume (recovering K n C j) ≤ ENNReal.ofReal (Real.pi/(16*C^2)) := by
    simpa only [not_eventually,not_lt] using hbad
  have hvol := area_of_eventual_membership hi hfreq
  have hsub : outer ⊆ (outer \ inner) ∪ inner := by
    intro w hw
    by_cases h : w ∈ inner
    · exact Or.inr h
    · exact Or.inl ⟨hw,h⟩
  have hb : volume outer ≤ ENNReal.ofReal (Real.pi/(16*C^2)) + volume inner :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hvol le_rfl))
  unfold outer inner at hb
  rw [disk_volume _ hR.le,disk_volume _ hr.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hb
  have he : Real.pi/(16*C^2) + Real.pi*r^2 < Real.pi*R^2 := by
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    have h2 : (1:ℝ) ≤ (m:ℝ)^2 := by nlinarith only [h1]
    unfold r R
    field_simp
    nlinarith only [h2]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < Real.pi*R^2) |>.mpr he).not_ge hb

theorem statement_iff_recovering :
    _root_.ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L], ∀ N : ℕ, ∃ n ≥ N, ∃ C : ℝ, (N:ℝ)+1 ≤ C ∧
        ∃ᶠ j : ℕ in atTop, volume (recovering L n C j) ≤ ENNReal.ofReal (Real.pi/(16*C^2)) := by
  constructor
  · intro h L _ _ N
    obtain ⟨n,hn,C,hC,hj⟩ := statement_iff_contracting.mp h L N
    exact ⟨n,hn,C,hC,hj.mono fun j hj' =>
      (measure_mono (show recovering L n C j ⊆ contractingCenters L n C j from
        fun _ hw => hw.1)).trans hj'⟩
  · intro h L _ _
    apply (entire_iff_field L).mpr
    have hd := mixedThetaEntireReading_differentiable L
    rw [field_iff_sparse, sparse_iff hd.differentiableOn, thin_iff hd.differentiableOn]
    intro s hs hz
    obtain ⟨m,hm,ho,_⟩ := entire_order L hs hz
    obtain ⟨N,A,_,hA⟩ := forced_recovery L hs hm ho
    obtain ⟨J,hJ⟩ := exists_nat_gt A
    obtain ⟨n,hn,C,hC,hj⟩ := h L (max N J)
    have hl : (J : ℝ) ≤ ↑(max N J) := Nat.cast_le.mpr (le_max_right _ _)
    obtain ⟨j,hsmall,hbig⟩ := (hj.and_eventually
      (hA n ((le_max_left _ _).trans hn) C (by linarith only [hl,hJ,hC]))).exists
    exact hbig.not_ge hsmall

end FieldTarget.PaintBlock.Motion.Turn
end
#print axioms FieldTarget.PaintBlock.Motion.Turn.forced_recovery
#print axioms FieldTarget.PaintBlock.Motion.Turn.statement_iff_recovering
