import LiuAreaCoefficients
import LiuAreaSchwarz

/-! A one-sided comparison of finite sums in the squared coordinate.
The constant is allowed to depend on the box. It has to work across
all observation points in that box. -/

noncomputable section
namespace FieldTarget.AreaReview.Scale
open Complex Set Filter Topology StripCover ArtinPrimitiveRootsConjecture

variable (K : Type) [Field K] [NumberField K]

def slope (m : ℕ) (w : ℂ) : ℝ :=
  (weighted K m w / ((w-1/2)*paired K m w)).re

theorem slope_limit {w : ℂ} (hw : w ∈ right) (h : mixedThetaEntireReading K w ≠ 0) :
    Tendsto (fun m => slope K m w) atTop (𝓝 (logDeriv (mixedThetaEntireReading K) w).re) := by
  have hs := finite_limit K hw h (w-1)
  simpa only [finiteReading, radial, jet, sub_sub_cancel, one_mul, logDeriv_apply,
    TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, Function.comp_def, slope] using
    (continuous_re.continuousAt.tendsto.comp hs)

/-- The sign test can be performed by additions and multiplications of
the real and imaginary components. -/
theorem division_free {A B : ℂ} {C : ℝ} (hc : 0 ≤ C) :
    -C ≤ (A/B).re ↔ 0 ≤ A.re*B.re + A.im*B.im + C * normSq B := by
  by_cases hB : B = 0
  · simp [hB, hc]
  rw [div_re, ← add_div, le_div_iff₀ (normSq_pos.mpr hB)]
  constructor <;> intro h <;> linarith

def LowerSlopes : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ rightBox n,
    ∃ᶠ m : ℕ in atTop, -C ≤ slope K m w

theorem slopes_of_field (h : DedekindZetaRH K) : LowerSlopes K := by
  have hd := mixedThetaEntireReading_differentiable K
  have hn := (thin_iff hd.differentiableOn).mp
    ((sparse_iff hd.differentiableOn).mp ((field_iff_sparse K).mp h))
  have hc : ContinuousOn (logDeriv (mixedThetaEntireReading K)) right :=
    hd.deriv.continuous.continuousOn.div hd.continuous.continuousOn hn
  intro n
  have hcompact : IsCompact (rightBox n) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn
    (hc.mono (fun _ hw => rightBox_subset hw))
  refine ⟨|C|+1,by positivity,?_⟩
  intro w hw
  have hi : w ∈ right := rightBox_subset hw
  have hu := ((abs_re_le_norm _).trans (hC w hw)).trans (le_abs_self C)
  have hl : -(|C|+1) < (logDeriv (mixedThetaEntireReading K) w).re := by
    linarith [(abs_le.mp hu).1]
  exact ((slope_limit K hi (hn _ hi)).eventually (lt_mem_nhds hl)).frequently.mono
    (fun _ hh => le_of_lt hh)

theorem entire_order {s : ℂ} (hs : s ∈ right) (hz : mixedThetaEntireReading K s = 0) :
    ∃ m : ℕ, 0 < m ∧ analyticOrderAt (mixedThetaEntireReading K) s = m ∧
      analyticOrderAt (mixedThetaContinuation K) s = m := by
  have hl : 0 < s.re := (by norm_num : (0:ℝ) < 1/2).trans hs.1
  have he : mixedThetaEntireReading K =ᶠ[𝓝 s] mixedThetaSignedReading K := by
    have ho : IsOpen right := isOpen_Ioo.preimage continuous_re
    filter_upwards [ho.mem_nhds hs] with w hw
    exact mixedThetaEntireReading_eq_signed K w ((by norm_num : (0:ℝ) < 1/2).trans hw.1) hw.2
  rw [he.eq_of_nhds] at hz
  obtain ⟨m,hm,ho,ho'⟩ := field_zero_order K hl hs.2
    ((mixedThetaSignedReading_zero_iff K s hl hs.2).mp hz)
  exact ⟨m,hm,(analyticOrderAt_congr he).trans ho',ho⟩

theorem near_order {s : ℂ} {m : ℕ} (ho : analyticOrderAt (mixedThetaEntireReading K) s = m) :
    ∀ᶠ w in 𝓝[≠] s, mixedThetaEntireReading K w ≠ 0 := by
  have ha := (mixedThetaEntireReading_differentiable K).analyticAt s
  obtain ⟨g,hg,hne,he⟩ := ha.analyticOrderAt_eq_natCast.mp ho
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hne).filter_mono nhdsWithin_le_nhds] with w hw hwg hn
  rw [hwg, smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hw)) hn

/-- Fixed displacement first, then arbitrarily accurate finite sums.
The scaled real slope approaches the full order from the left. -/
theorem left_order {s : ℂ} {m : ℕ} (hs : s ∈ right)
    (ho : analyticOrderAt (mixedThetaEntireReading K) s = m) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop,
      |(-t) * slope K k (s - (t:ℂ)) - m| < δ := by
  have ht : Tendsto (fun t : ℝ => s-(t:ℂ)) (𝓝[>] 0) (𝓝[≠] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : ContinuousAt (fun t : ℝ => s-(t:ℂ)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t h
      change 0 < t at h
      simpa using h.ne'
  have hr := radial_limit ((mixedThetaEntireReading_differentiable K).analyticAt s) ho
  have hv : Tendsto (fun t : ℝ => -t * (logDeriv (mixedThetaEntireReading K) (s-(t:ℂ))).re)
      (𝓝[>] 0) (𝓝 (m:ℝ)) := by
    have hlim := continuous_re.continuousAt.tendsto.comp (hr.comp ht)
    rw [Complex.natCast_re] at hlim
    refine hlim.congr' (.of_forall fun t => ?_)
    change (((s-(t:ℂ)-s) * deriv (mixedThetaEntireReading K) (s-(t:ℂ))) /
      mixedThetaEntireReading K (s-(t:ℂ))).re = _
    rw [mul_div_assoc, ← logDeriv_apply, show s-(t:ℂ)-s = -(t:ℂ) by ring]
    simp [Complex.mul_re]
  have hi : ∀ᶠ w in 𝓝[≠] s, w ∈ right :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_Ioo.preimage continuous_re : IsOpen right).mem_nhds hs)
  filter_upwards [ht.eventually hi, ht.eventually (near_order K ho),
    (Metric.tendsto_nhds.mp hv) δ hδ] with t hw hn he
  have he' := Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr he)
  have hit := ((slope_limit K hw hn).const_mul (-t)).eventually he'
  simpa only [Metric.mem_ball, Real.dist_eq] using hit

theorem field_of_slopes (h : LowerSlopes K) : DedekindZetaRH K := by
  have hd := mixedThetaEntireReading_differentiable K
  rw [field_iff_sparse, sparse_iff hd.differentiableOn, thin_iff hd.differentiableOn]
  intro s hs hz
  obtain ⟨m,hm,ho,_⟩ := entire_order K hs hz
  obtain ⟨n,hn⟩ := rightBox_exhaustion s hs.1 hs.2
  obtain ⟨C,hC,hbound⟩ := h (n+1)
  have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, t*C < 1/2 := by
    have ht : Tendsto (fun t : ℝ => t*C) (𝓝[>] 0) (𝓝 (0*C)) :=
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const C
    exact ht.eventually (gt_mem_nhds (by norm_num))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (room n) := Ioo_mem_nhdsGT (room_pos n)
  obtain ⟨t,⟨ht0,htr⟩,htC,hk⟩ :=
    (ht.and (hc.and (left_order K hs ho (by norm_num : (0:ℝ) < 1/2)))).exists
  have hw : s-(t:ℂ) ∈ rightBox (n+1) := by
    apply next_box hn
    simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_of_pos ht0] using htr
  obtain ⟨k,hlo,hhi⟩ := ((hbound _ hw).and_eventually hk).exists
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  linarith only [hm',htC,(abs_lt.mp hhi).1,mul_le_mul_of_nonneg_left hlo ht0.le]

theorem field_iff_lowerSlopes : DedekindZetaRH K ↔ LowerSlopes K :=
  ⟨slopes_of_field K, field_of_slopes K⟩

/-- Only two sums are needed. In particular, an exactly zero truncation
passes by equality and makes no assertion about the next truncation. -/
def quadratic (m : ℕ) (w : ℂ) (C : ℝ) : ℝ :=
  let A := weighted K m w
  let B := (w-1/2)*paired K m w
  A.re*B.re + A.im*B.im + C * normSq B

theorem field_iff_quadratic :
    DedekindZetaRH K ↔ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ rightBox n, ∃ᶠ m : ℕ in atTop, 0 ≤ quadratic K m w C := by
  rw [field_iff_lowerSlopes, LowerSlopes]
  refine forall_congr' fun n => exists_congr fun C => and_congr_right fun hc => ?_
  simp only [slope, division_free hc, quadratic]

end FieldTarget.AreaReview.Scale
end
