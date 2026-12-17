import LiuPaintMatched
import Mathlib.MeasureTheory.Measure.Continuity

/-! At a zero of order m the real part of the logarithmic derivative
has a pole plus a bounded term. The exact disk for the pole gives a
lower bound on the area where the ordered comparison fails. This
criterion still requires an estimate on the arithmetic coefficients. -/
noncomputable section
namespace FieldTarget.AreaReview.Scale
open Complex Set MeasureTheory Filter Topology StripCover ArtinPrimitiveRootsConjecture

/-- For the pure pole, the negative real tail is precisely a disk
tangent at the centre of the pole. -/
theorem pole_disk {m C : ℝ} (hm : 0 < m) (hC : 0 < C) (s w : ℂ) :
    ((m:ℂ)/(w-s)).re < -C ↔
      w ∈ Metric.ball (s - ((m/(2*C):ℝ):ℂ)) (m/(2*C)) := by
  let r := m/(2*C)
  have hr : 0 < r := by unfold r; positivity
  have hm' : m = C * (2*r) := by unfold r; field_simp
  by_cases h : w = s
  · subst w
    change _ ↔ s ∈ Metric.ball (s-(r:ℂ)) r
    simp [Metric.mem_ball, abs_of_pos hr, not_lt.mpr hC.le]
  change _ ↔ w ∈ Metric.ball (s-(r:ℂ)) r
  rw [Metric.mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) hr.le,
    show w - (s-(r:ℂ)) = (w-s)+(r:ℂ) by ring,Complex.sq_norm,
    Complex.div_re,ofReal_re,ofReal_im,zero_mul,zero_div,add_zero,
    div_lt_iff₀ (normSq_pos.mpr (sub_ne_zero.mpr h))]
  have e : normSq ((w-s)+(r:ℂ)) = normSq (w-s) + 2*r*(w-s).re + r^2 := by
    simp only [normSq_apply, add_re, add_im, ofReal_re, ofReal_im]
    ring
  rw [e,hm']
  constructor
  · intro he
    apply lt_of_mul_lt_mul_left _ hC.le
    linarith only [he]
  · intro he
    linarith only [mul_lt_mul_of_pos_left he hC]

theorem split_pole {F : ℂ → ℂ} {s : ℂ} {m : ℕ} (hf : AnalyticAt ℂ F s)
    (ho : analyticOrderAt F s = m) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ w in 𝓝[≠] s,
      |(logDeriv F w).re - ((m:ℂ)/(w-s)).re| < M := by
  obtain ⟨g,hg,hne,he⟩ := hf.analyticOrderAt_eq_natCast.mp ho
  have heq : F =ᶠ[𝓝 s] fun w => (w-s)^m * g w := by
    simpa only [smul_eq_mul, EventuallyEq] using he
  have hlog : ContinuousAt (logDeriv g) s :=
    hg.deriv.continuousAt.div hg.continuousAt hne
  have hc : ContinuousAt (fun w => |(logDeriv g w).re|) s :=
    (continuous_re.continuousAt.comp hlog).abs
  refine ⟨|(logDeriv g s).re| + 1, by positivity, ?_⟩
  have hbd := hc.eventually (gt_mem_nhds (lt_add_one |(logDeriv g s).re|))
  filter_upwards [self_mem_nhdsWithin, heq.filter_mono nhdsWithin_le_nhds,
    heq.deriv.filter_mono nhdsWithin_le_nhds, hbd.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hne).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with w hw hv hd hb hn ha
  have hnw : w - s ≠ 0 := sub_ne_zero.mpr hw
  have hf' : DifferentiableAt ℂ (fun t : ℂ => t-s) w := by fun_prop
  have hu : deriv (fun t : ℂ => t-s) w = 1 := ((hasDerivAt_id' w).sub_const s).deriv
  rw [logDeriv_apply, hd, hv, ← logDeriv_apply,
    logDeriv_fun_mul (f := fun t : ℂ => (t-s)^m) (g := g) w (pow_ne_zero m hnw) hn
      (hf'.pow m) ha.differentiableAt, logDeriv_fun_pow hf' m,
    logDeriv_apply (fun t : ℂ => t-s), hu, ← mul_div_assoc, mul_one, add_re, add_sub_cancel_left]
  exact hb

/-- The cutoff for the eventual inclusion can depend on the point. -/
theorem area_of_eventual_membership {E : ℕ → Set ℂ} {D : Set ℂ} {c : ENNReal}
    (hi : ∀ w ∈ D, ∀ᶠ j in atTop, w ∈ E j)
    (hb : ∃ᶠ j in atTop, volume (E j) ≤ c) : volume D ≤ c := by
  let U (k : ℕ) := {w | ∀ j ≥ k, w ∈ E j}
  have hm : Monotone U := fun _ _ hk _ hw j hj => hw j (hk.trans hj)
  have hu : D ⊆ ⋃ k, U k :=
    fun w hw => mem_iUnion.mpr (eventually_atTop.mp (hi w hw))
  refine (measure_mono hu).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun k => ?_
  obtain ⟨j,hj,hk⟩ := (hb.and_eventually (eventually_ge_atTop k)).exists
  exact (measure_mono (show U k ⊆ E j from fun _ hw => hw j hk)).trans hj

theorem disk_volume (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball z r) = ENNReal.ofReal (Real.pi * r^2) := by
  rw [Complex.volume_ball, mul_comm Real.pi, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hr, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem disk_inside {s w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : w ∈ Metric.ball (s-(r:ℂ)) r) :
    w ≠ s ∧ dist w s < 2*r := by
  constructor
  · intro he
    subst w
    simp [Metric.mem_ball,abs_of_pos hr] at hw
  · have h := dist_triangle w (s-(r:ℂ)) s
    have he : dist (s-(r:ℂ)) s = r := by simp [abs_of_pos hr]
    linarith only [Metric.mem_ball.mp hw,h,he]

variable (K : Type) [Field K] [NumberField K]

/-- The sign failure of the finite test, inside one original right box. -/
def failures (n : ℕ) (C : ℝ) (j : ℕ) : Set ℂ :=
  {w ∈ rightBox n | slope K j w < -C}

theorem uniform_slopes (h : DedekindZetaRH K) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j : ℕ in atTop, ∀ w ∈ rightBox n, |slope K j w| ≤ B := by
  have hd := mixedThetaEntireReading_differentiable K
  have hn := (thin_iff hd.differentiableOn).mp
    ((sparse_iff hd.differentiableOn).mp ((field_iff_sparse K).mp h))
  have ho : IsOpen right := isOpen_Ioo.preimage continuous_re
  have hi : rightBox n ⊆ right := fun _ hw => rightBox_subset hw
  have hc : IsCompact (rightBox n) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨b,hb,hlo⟩ := hc.exists_forall_le' hd.continuous.continuousOn.norm
    (a := 0) (fun w hw => norm_pos_iff.mpr (hn w (hi hw)))
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hd.deriv.continuous.continuousOn
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp
    (derivative_local K) _ hi hc
  obtain ⟨N,hN⟩ := paired_approx K n (show 0 < b/2 by positivity)
  refine ⟨(|M|+1)/(b/2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N, Metric.tendstoUniformlyOn_iff.mp hU 1 one_pos]
    with j hj hj' w hw
  have hp : b/2 ≤ ‖paired K j w‖ := by
    have hh := abs_norm_sub_norm_le (mixedThetaEntireReading K w) (paired K j w)
    linarith only [hlo w hw, hN j hj w hw, le_trans (le_abs_self _) hh]
  have hd' : ‖deriv (paired K j) w‖ ≤ |M|+1 := by
    have hh := hj' w hw
    rw [dist_eq_norm] at hh
    have ha := abs_norm_sub_norm_le (deriv (mixedThetaEntireReading K) w) (deriv (paired K j) w)
    change ‖deriv (mixedThetaEntireReading K) w - deriv (paired K j) w‖ < 1 at hh
    linarith only [hh, hM w hw, le_abs_self M, (abs_le.mp ha).1]
  have hu : w-1/2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hh : 1/2 < w.re := (hi hw).1
    rw [he] at hh
    norm_num at hh
  unfold slope
  rw [weighted_eq]
  change |(((w-1/2)*deriv (paired K j) w)/((w-1/2)*paired K j w)).re| ≤ _
  rw [mul_div_mul_left _ _ hu]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_div]
  exact div_le_div₀ (by positivity) hd' (by positivity) hp

theorem forced_disk {s : ℂ} {m : ℕ} (hs : s ∈ right) (hm : 0 < m)
    (ho : analyticOrderAt (mixedThetaEntireReading K) s = m) :
    ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ n ≥ N, ∀ C > A,
      let r := (m:ℝ)/(2*(C+M))
      ∀ w ∈ Metric.ball (s-(r:ℂ)) r, ∀ᶠ j in atTop, w ∈ failures K n C j := by
  obtain ⟨M,hM,hpole⟩ :=
    split_pole ((mixedThetaEntireReading_differentiable K).analyticAt s) ho
  obtain ⟨ε,hε,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show right ∈ 𝓝 s from (isOpen_Ioo.preimage continuous_re : IsOpen right).mem_nhds hs)
  obtain ⟨N,hN⟩ := captures (isCompact_closedBall s ε) hball
  obtain ⟨d,hd,hloc⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hpole.and (near_order K ho)))
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmin := lt_min hε hd
  refine ⟨M,hM,N,m / min ε d,div_pos hm' hmin,?_⟩
  intro n hn C hC
  have hc := (div_pos hm' hmin).trans hC
  let r := (m:ℝ)/(2*(C+M))
  have hr : 0 < r := by unfold r; positivity
  have hrr : 2*r < min ε d := by
    have he : 2*r = (m:ℝ)/(C+M) := by unfold r; field_simp
    rw [he,div_lt_iff₀ (by positivity)]
    have hmax := (div_lt_iff₀ hmin).mp hC
    nlinarith only [hmax,mul_pos hmin hM]
  dsimp only
  intro w hw
  obtain ⟨hne,hw'⟩ := disk_inside hr hw
  have hw'' := hw'.trans hrr
  have hb : w ∈ Metric.closedBall s ε :=
    Metric.mem_closedBall.mpr (hw''.le.trans (min_le_left _ _))
  obtain ⟨hpart,hz⟩ := hloc (hw''.trans_le (min_le_right _ _)) hne
  have hp := (pole_disk hm' (add_pos hc hM) s w).mpr hw
  rw [ofReal_natCast] at hp
  have hl : (logDeriv (mixedThetaEntireReading K) w).re < -C := by
    linarith only [hp, (abs_lt.mp hpart).2]
  filter_upwards [(slope_limit K (hball hb) hz).eventually (gt_mem_nhds hl)] with j hj
  exact ⟨hN n hn hb,hj⟩

/-- A zero of order m forces a failure area strictly above π(q/C)²
for every q below m/2, on every sufficiently large box and at every
sufficiently high threshold. The truncation cutoff is last. -/
theorem forced_area {s : ℂ} {m : ℕ} (hs : s ∈ right) (hm : 0 < m)
    (ho : analyticOrderAt (mixedThetaEntireReading K) s = m)
    {q : ℝ} (hq : 0 < q) (hq' : 2*q < m) :
    ∃ N : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ n ≥ N, ∀ C > A, ∀ᶠ j in atTop,
      ENNReal.ofReal (Real.pi*(q/C)^2) < volume (failures K n C j) := by
  obtain ⟨M,hM,N,A,hA,h⟩ := forced_disk K hs hm ho
  have hd := sub_pos.mpr hq'
  refine ⟨N, max A (2*q*M/(m-2*q)), hA.trans_le (le_max_left _ _), ?_⟩
  intro n hn C hC
  obtain ⟨hc,hqC⟩ := max_lt_iff.mp hC
  have hc0 := hA.trans hc
  let r := (m:ℝ)/(2*(C+M))
  have hr : 0 < r := by unfold r; positivity
  have hqr : q/C < r := by
    apply (div_lt_div_iff₀ hc0 (by positivity : 0 < 2*(C+M))).mpr
    linarith only [(div_lt_iff₀ hd).mp hqC]
  by_contra hbad
  have hfreq : ∃ᶠ j in atTop,
      volume (failures K n C j) ≤ ENNReal.ofReal (Real.pi*(q/C)^2) := by
    simpa only [not_eventually,not_lt] using hbad
  have hvol := area_of_eventual_membership (h n hn C hc) hfreq
  rw [disk_volume _ hr.le] at hvol
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < Real.pi*r^2) |>.mpr
    (mul_lt_mul_of_pos_left (sq_lt_sq₀ (by positivity) hr.le |>.mpr hqr) Real.pi_pos)).not_ge hvol

/-- A single choice of threshold and box suffices at each requested
scale N. The length of the finite sum may be chosen afterwards. -/
def SmallFailures (q : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ C : ℝ, (N:ℝ)+1 ≤ C ∧ ∃ᶠ j : ℕ in atTop,
    volume (failures K n C j) ≤ ENNReal.ofReal (Real.pi*(q/C)^2)

theorem field_iff_small_failures {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    DedekindZetaRH K ↔ SmallFailures K q := by
  constructor
  · intro h N
    obtain ⟨B,hB,hb⟩ := uniform_slopes K h N
    refine ⟨N,le_rfl,max B (N+1),le_max_right _ _,?_⟩
    apply Filter.Eventually.frequently
    filter_upwards [hb] with j hj
    have he : failures K N (max B (N+1)) j = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      have hl := (abs_le.mp (hj w hw.1)).1
      exact hw.2.not_ge ((neg_le_neg (le_max_left _ _)).trans hl)
    rw [he,measure_empty]
    exact bot_le
  · intro h
    have hd := mixedThetaEntireReading_differentiable K
    rw [field_iff_sparse, sparse_iff hd.differentiableOn, thin_iff hd.differentiableOn]
    intro s hs hz
    obtain ⟨m,hm,ho,_⟩ := entire_order K hs hz
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    obtain ⟨N,A,_,hA⟩ := forced_area K hs hm ho hq (by linarith only [hq',hm'])
    obtain ⟨L,hL⟩ := exists_nat_gt A
    obtain ⟨n,hn,C,hC,hj⟩ := h (max N L)
    have hl : (L : ℝ) ≤ ↑(max N L) := Nat.cast_le.mpr (le_max_right _ _)
    obtain ⟨j,hsmall,hbig⟩ := (hj.and_eventually
      (hA n ((le_max_left _ _).trans hn) C (by linarith only [hl,hL,hC]))).exists
    exact hbig.not_ge hsmall

end FieldTarget.AreaReview.Scale

namespace FieldTarget.PaintBlock
open MeasureTheory Filter StripCover ArtinPrimitiveRootsConjecture AreaReview.Scale
variable (K : Type) [Field K] [NumberField K]

def misaligned (n : ℕ) (C : ℝ) (j : ℕ) : Set ℂ :=
  {w ∈ rightBox n | ¬ aligned (leftRow K j w) (rightRow K j w C)}

theorem misaligned_eq (n : ℕ) {C : ℝ} (hc : 0 ≤ C) (j : ℕ) :
    misaligned K n C j = failures K n C j := by
  ext w
  simp only [misaligned, failures, Set.mem_ofPred_eq, aligned_iff]
  refine and_congr_right fun _ => ?_
  rw [← not_le, AreaReview.Scale.slope, division_free hc]
  apply not_congr
  change _ ↔ 0 ≤ quadratic K j w C
  constructor <;> intro h <;> linarith only [exact_gap K j w C, h]

theorem field_iff_area_of_misalignment {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    DedekindZetaRH K ↔ ∀ N : ℕ, ∃ n ≥ N, ∃ C : ℝ, (N:ℝ)+1 ≤ C ∧
      ∃ᶠ j : ℕ in atTop, volume (misaligned K n C j) ≤ ENNReal.ofReal (Real.pi*(q/C)^2) := by
  rw [field_iff_small_failures K hq hq', SmallFailures]
  refine forall_congr' fun N => exists_congr fun n => and_congr_right fun _ =>
    exists_congr fun C => and_congr_right fun hc => ?_
  have hc' : 0 ≤ C := le_trans (by positivity : (0:ℝ) ≤ N+1) hc
  simp only [misaligned_eq K n hc']

end FieldTarget.PaintBlock
end
