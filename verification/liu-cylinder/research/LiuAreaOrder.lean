import LiuFieldArea
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! At a zero of finite positive order, the sublevel set cut out in
one fixed neighbourhood is squeezed between two asymptotically equal
disks. The area and its response to a change of threshold follow. -/
noncomputable section
namespace FieldTarget.AreaReview
open Complex Set MeasureTheory Filter Topology ArtinPrimitiveRootsConjecture

/-- Inside a fixed disk about the zero, all sufficiently small sublevel
sets lie between the concentric disks of relative radii a and b. -/
def RoundAt (F : ℂ → ℂ) (z : ℂ) (m : ℕ) (R c : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < 1 → 1 < b →
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      Metric.ball z (a*t) ⊆ low F (Metric.ball z R) (c*t^m) ∧
      low F (Metric.ball z R) (c*t^m) ⊆ Metric.ball z (b*t)

theorem round_of_factor {F g : ℂ → ℂ} {z : ℂ} {m : ℕ}
    (hm : 0 < m) (hg : ContinuousAt g z) (hne : g z ≠ 0)
    (he : ∀ᶠ w in 𝓝 z, F w = (w-z)^m * g w) :
    ∃ R : ℝ, 0 < R ∧ RoundAt F z m R ‖g z‖ := by
  have hc := norm_pos_iff.mpr hne
  have half : ∀ᶠ w in 𝓝 z, ‖g z‖/2 < ‖g w‖ :=
    hg.norm.eventually (lt_mem_nhds (by linarith))
  obtain ⟨R,hR,hbox⟩ := Metric.eventually_nhds_iff.mp (he.and half)
  refine ⟨R,hR,?_⟩
  intro a b ha ha' hb
  have hu : ∀ᶠ w in 𝓝 z, ‖g w‖ * a ^ m < ‖g z‖ :=
    (hg.norm.mul_const _).eventually (gt_mem_nhds
      (mul_lt_of_lt_one_right hc (pow_lt_one₀ ha.le ha' hm.ne')))
  have hl : ∀ᶠ w in 𝓝 z, ‖g z‖ < ‖g w‖ * b ^ m :=
    (hg.norm.mul_const _).eventually (lt_mem_nhds
      (lt_mul_of_one_lt_right hc (one_lt_pow₀ hb hm.ne')))
  obtain ⟨d,hd,hclose⟩ := Metric.eventually_nhds_iff.mp (hu.and hl)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR (half_pos hd))] with t ht
  obtain ⟨ht0,htr,htd⟩ := show 0 < t ∧ t < R ∧ t < d/2 from ⟨ht.1,lt_min_iff.mp ht.2⟩
  have eq (w : ℂ) (hw : dist w z < R) : ‖F w‖ = ‖g w‖ * dist w z ^ m := by
    rw [(hbox hw).1, norm_mul, norm_pow, dist_eq_norm, mul_comm]
  constructor
  · intro w hw
    have hw' := Metric.mem_ball.mp hw
    have hwt := hw'.trans (mul_lt_of_lt_one_left ht0 ha')
    have hi := hwt.trans htr
    refine ⟨hi, ?_⟩
    rw [eq w hi]
    calc
      _ ≤ ‖g w‖ * (a*t)^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hw'.le _) (norm_nonneg _)
      _ = (‖g w‖ * a^m) * t^m := by rw [mul_pow, mul_assoc]
      _ < _ := mul_lt_mul_of_pos_right (hclose (show dist w z < d by linarith)).1 (by positivity)
  · intro w hw
    have hi := Metric.mem_ball.mp hw.1
    have hv := hw.2
    rw [eq w hi] at hv
    have near : dist w z < 2 * t := by
      by_contra! hfar
      have h2 : (2 : ℝ) ≤ 2^m := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ m from hm)
      apply hv.not_ge
      calc
        _ ≤ (‖g w‖ * 2^m) * t^m := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (show ‖g z‖ ≤ ‖g w‖ * 2 by linarith [(hbox hi).2]).trans
            (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = ‖g w‖ * (2*t)^m := by rw [mul_pow, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfar m) (norm_nonneg _)
    change dist w z < b*t
    by_contra! hfar
    apply hv.not_ge
    calc
      _ ≤ (‖g w‖ * b^m) * t^m :=
        mul_le_mul_of_nonneg_right (hclose (show dist w z < d by linarith)).2.le (by positivity)
      _ = ‖g w‖ * (b*t)^m := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (lt_trans zero_lt_one hb).le ht0.le) hfar m) (norm_nonneg _)

private theorem disk_real (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball z r) = r^2 * Real.pi := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi]

/-- Area in a fixed neighbourhood at the original, unscaled threshold. -/
def paintArea (F : ℂ → ℂ) (z : ℂ) (R ε : ℝ) : ℝ :=
  volume.real (low F (Metric.ball z R) ε)

variable {F : ℂ → ℂ} {z : ℂ} {m : ℕ} {R c : ℝ}

theorem RoundAt.area (h : RoundAt F z m R c) :
    Tendsto (fun t : ℝ => paintArea F z R (c*t^m) / t^2) (𝓝[>] 0) (𝓝 Real.pi) := by
  have hc : ContinuousAt (fun x : ℝ => x^2 * Real.pi) 1 := by fun_prop
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    have ev : ∀ᶠ a : ℝ in 𝓝 1, l < a^2 * Real.pi :=
      hc.eventually (lt_mem_nhds (by simpa using hl))
    have below : ∀ᶠ a in 𝓝[<] (1:ℝ), a ∈ Ioo 0 1 := Ioo_mem_nhdsLT (by norm_num)
    obtain ⟨a,⟨ha,ha'⟩,hh⟩ := (below.and (ev.filter_mono nhdsWithin_le_nhds)).exists
    filter_upwards [self_mem_nhdsWithin, h a 2 ha ha' (by norm_num)] with t ht he
    change 0 < t at ht
    have hfin : volume (low F (Metric.ball z R) (c*t^m)) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (fun _ hw => hw.1 : low F (Metric.ball z R) (c*t^m) ⊆
        Metric.ball z R)) measure_ball_lt_top).ne
    apply (lt_div_iff₀ (sq_pos_of_pos ht)).mpr
    refine lt_of_lt_of_le ?_ (measureReal_mono he.1 hfin)
    rw [disk_real z (by positivity), mul_pow, mul_right_comm _ _ Real.pi]
    exact mul_lt_mul_of_pos_right hh (by positivity)
  · intro l hl
    have ev : ∀ᶠ b : ℝ in 𝓝 1, b^2 * Real.pi < l :=
      hc.eventually (gt_mem_nhds (by simpa using hl))
    have above : ∀ᶠ b in 𝓝[>] (1:ℝ), b ∈ Ioi 1 := self_mem_nhdsWithin
    obtain ⟨b,hb,hh⟩ := (above.and (ev.filter_mono nhdsWithin_le_nhds)).exists
    change 1 < b at hb
    filter_upwards [self_mem_nhdsWithin, h (1/2) b (by norm_num) (by norm_num) hb] with t ht he
    change 0 < t at ht
    apply (div_lt_iff₀ (sq_pos_of_pos ht)).mpr
    refine lt_of_le_of_lt (measureReal_mono he.2 measure_ball_lt_top.ne) ?_
    have hb0 := zero_lt_one.trans hb
    rw [disk_real z (by positivity), mul_pow, mul_right_comm _ _ Real.pi]
    exact mul_lt_mul_of_pos_right hh (by positivity)

/-- The true area asymptotic in the original threshold, with its leading
constant. The exponent is independent of the nonvanishing factor. -/
theorem RoundAt.power_law (h : RoundAt F z m R c) (hm : 0 < m) (hc : 0 < c) :
    Tendsto (fun ε : ℝ => paintArea F z R ε / ε ^ (2 / (m:ℝ))) (𝓝[>] 0)
      (𝓝 (Real.pi / c ^ (2 / (m:ℝ)))) := by
  have hp : 0 < (m:ℝ)⁻¹ := by positivity
  let r := fun ε : ℝ => (ε/c) ^ (m:ℝ)⁻¹
  have ht : Tendsto r (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hd : Tendsto (fun ε : ℝ => ε/c) (𝓝[>] 0) (𝓝 0) := by
        have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa using he.div_const c
      simpa only [r, Real.zero_rpow hp.ne'] using (hd.rpow_const (Or.inr hp.le))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε at hε
      exact Real.rpow_pos_of_pos (div_pos hε hc) _
  refine ((h.area.comp ht).div_const (c ^ (2 / (m:ℝ)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have hpow : c * r ε ^ m = ε := by
    rw [show r ε ^ m = ε/c from Real.rpow_inv_natCast_pow (by positivity) hm.ne',
      mul_div_cancel₀ _ hc.ne']
  have hsq : r ε ^ 2 * c ^ (2 / (m:ℝ)) = ε ^ (2 / (m:ℝ)) := by
    have hhalf : r ε ^ 2 = (ε/c) ^ (2 / (m:ℝ)) := by
      rw [show 2 / (m:ℝ) = (m:ℝ)⁻¹ * (↑(2:ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    rw [hhalf, ← Real.mul_rpow (by positivity) hc.le, div_mul_cancel₀ _ hc.ne']
  dsimp only [Function.comp_apply]
  rw [hpow, div_div, hsq]

/-- The quotient after any fixed positive rescaling of the threshold. -/
theorem RoundAt.rescale (h : RoundAt F z m R c) (hm : 0 < m) (hc : 0 < c)
    {q : ℝ} (hq : 0 < q) :
    Tendsto (fun ε : ℝ => paintArea F z R (q*ε) / paintArea F z R ε)
      (𝓝[>] 0) (𝓝 (q ^ (2 / (m:ℝ)))) := by
  have ht : Tendsto (fun ε : ℝ => q * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using he.const_mul q
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hq hε
  have ha := h.power_law hm hc
  have hp : 0 < Real.pi / c ^ (2 / (m:ℝ)) := by positivity
  have hlim := ((ha.comp ht).div ha hp.ne').mul_const (q ^ (2 / (m:ℝ)))
  rw [div_self hp.ne', one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  simp only [Pi.div_apply, Function.comp_apply]
  rw [Real.mul_rpow hq.le hε.le]
  have h₁ : q ^ (2 / (m:ℝ)) ≠ 0 := by positivity
  have h₂ : ε ^ (2 / (m:ℝ)) ≠ 0 := by positivity
  rw [div_div_div_comm, mul_div_cancel_right₀ _ h₂, div_mul_cancel₀ _ h₁]

theorem round_of_order (hf : AnalyticAt ℂ F z) (hm : 0 < m)
    (hord : analyticOrderAt F z = m) :
    ∃ R c : ℝ, 0 < R ∧ 0 < c ∧ RoundAt F z m R c := by
  obtain ⟨g,hg,hne,he⟩ := hf.analyticOrderAt_eq_natCast.mp hord
  obtain ⟨r,hr,h⟩ := round_of_factor (F := F) hm hg.continuousAt hne
    (by simpa only [smul_eq_mul] using he)
  exact ⟨r, ‖g z‖, hr, norm_pos_iff.mpr hne, h⟩

variable (K : Type) [Field K] [NumberField K]

/-- The pole residue rules out infinite order. The order on the two
readings agrees at this very input. No zero hypothesis is imported. -/
theorem field_zero_order {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1)
    (hz : mixedThetaContinuation K s = 0) :
    ∃ m : ℕ, 0 < m ∧ analyticOrderAt (mixedThetaContinuation K) s = m ∧
      analyticOrderAt (mixedThetaSignedReading K) s = m := by
  have hZ := mixedThetaContinuation_isDedekind K
  have hs : s ∈ ({1}ᶜ : Set ℂ) := by
    change s ≠ 1
    rintro rfl
    exact hu.ne one_re
  have hA := hZ.1.analyticOnNhd isOpen_compl_singleton
  have hfin : analyticOrderAt (mixedThetaContinuation K) s ≠ ⊤ := by
    intro htop
    have hconn : IsConnected ({1}ᶜ : Set ℂ) :=
      isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _
    have hall := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn.isPreconnected
      hs (analyticOrderAt_eq_top.mp htop)
    have hr : (NumberField.dedekindZeta_residue K : ℂ) ≠ 0 := by
      exact_mod_cast NumberField.dedekindZeta_residue_ne_zero K
    have hnz := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne hr
    have hgt : ∀ᶠ t : ℝ in 𝓝[>] (1:ℝ), t ∈ Ioi (1:ℝ) := self_mem_nhdsWithin
    obtain ⟨t,ht,hn⟩ := (hgt.and hnz).exists
    have ht' : 1 < (t : ℂ).re := ht
    have ht1 : (t : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
      change (t:ℂ) ≠ 1
      intro he
      rw [he, one_re] at ht'
      exact ht'.false
    have he : mixedThetaContinuation K t = 0 := hall ht1
    apply hn
    rw [← hZ.2 _ ht', he, mul_zero]
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨k, Nat.pos_of_ne_zero ?_, hk.symm, ?_⟩
  · rintro rfl
    exact ((hA s hs).analyticOrderAt_eq_zero.mp (by simpa using hk.symm)) hz
  · rw [mixedThetaSignedReading_order_eq_continuation K hl hu, hk]

theorem reading_analytic {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1) :
    AnalyticAt ℂ (mixedThetaSignedReading K) s :=
  (mixedThetaSignedReading_differentiableOn K).analyticOnNhd
    (isOpen_Ioo.preimage continuous_re) s ⟨hl, hu⟩

/-- The area after halving the threshold has a limiting ratio fixed by
the multiplicity of the Dedekind continuation, throughout the open strip. -/
theorem field_halving {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1)
    (hz : mixedThetaContinuation K s = 0) :
    ∃ (m : ℕ) (R c : ℝ), 0 < m ∧ 0 < R ∧ 0 < c ∧
      analyticOrderAt (mixedThetaContinuation K) s = m ∧
      RoundAt (mixedThetaSignedReading K) s m R c ∧
      Tendsto (fun ε : ℝ => paintArea (mixedThetaSignedReading K) s R (ε/2) /
        paintArea (mixedThetaSignedReading K) s R ε)
        (𝓝[>] 0) (𝓝 ((1/2 : ℝ) ^ (2 / (m:ℝ)))) := by
  obtain ⟨k,hk,ho,ho'⟩ := field_zero_order K hl hu hz
  obtain ⟨r,b,hr,hb,h⟩ := round_of_order (reading_analytic K hl hu) hk ho'
  refine ⟨k,r,b,hk,hr,hb,ho,h,?_⟩
  simpa only [one_div, inv_mul_eq_div] using h.rescale hk hb (by norm_num : (0:ℝ) < 1/2)

/-- The limiting ratio distinguishes all positive multiplicities. -/
theorem halving_strictMono :
    StrictMonoOn (fun m : ℕ => (1/2:ℝ) ^ (2/(m:ℝ))) (Ioi 0) := by
  intro m hm n _ hmn
  change 0 < m at hm
  exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
    (div_lt_div_of_pos_left (by norm_num) (by positivity) (by exact_mod_cast hmn))

theorem first_ratios :
    (1/2 : ℝ) ^ (2 / (1 : ℝ)) = 1/4 ∧ (1/2 : ℝ) ^ (2 / (2 : ℝ)) = 1/2 ∧
    ((1/2 : ℝ) ^ (2 / (3 : ℝ))) ^ (3 : ℕ) = 1/4 := by
  have hs : (1/2 : ℝ) ^ (2 : ℝ) = 1/4 := by
    rw [Real.rpow_two]
    norm_num
  refine ⟨by simpa using hs, by norm_num, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  convert hs using 2 <;> norm_num

end FieldTarget.AreaReview
end
