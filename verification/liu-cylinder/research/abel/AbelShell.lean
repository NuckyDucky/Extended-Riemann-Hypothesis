import FieldAbel

/-!
# A compact test on each multiplicative window

I cancel the unknown constant and all earlier coefficients using two dilations.
The resulting Mellin multiplier may vanish on the boundary. I continue the
multiplied equation first and divide only inside a small disk around a strip zero.
-/
noncomputable section
namespace FieldTarget.Abel
open ArtinPrimitiveRootsConjecture AbelOscillation Filter Asymptotics Complex MeasureTheory
open scoped Topology ComplexConjugate
open private pref_transform ray_log ray_scale ray_eq cut_eq from AbelOscillation
open private fieldSeries from FieldAbel

variable (K : Type*) [Field K] [NumberField K]

private def base := (Set.Ioi (1 : ℝ)).indicator (rem (coeff K) 0)

private def step (b : ℂ) (g : ℝ → ℂ) (x : ℝ) := g x - b * g (1/2*x)

private def test := step (1/2) (step 1 (base K))

private lemma base_conv {s : ℂ} (hs : 3 < s.re) : MellinConvergent (base K) (1 - s) := by
  let D : ℝ := Module.finrank ℚ K
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hf : ∀ n, ‖coeff K n‖ ≤ D * n := fun n => (coeff_bounds K n).2
  have hd : ∀ n, ‖down (coeff K) n‖ ≤ D * n := by
    intro n
    by_cases hn : n = 0
    · simp [hn, down]
    rw [down, norm_div, norm_natCast]
    exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)).trans (hf n)
  have hi := (pref_transform hD hf (s := s) (by linarith)).1
  have hj := (pref_transform hD hd (s := s - 1) (by simp; linarith)).1
  rw [neg_sub] at hj
  have hl := (ray_log (z := 1-s) (by simp; linarith)).2.1
  unfold ExistsRay at hi hj hl
  have hr := hi.congr (ray_scale (coeff K) s).symm
  rw [base, MellinConvergent, cut_eq, IntegrableOn, integrable_indicator_iff measurableSet_Ioi,
    IntegrableOn, Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr
      (Set.Ioi_subset_Ioi zero_le_one)]
  simp only [rem, sub_zero, sub_mul]
  exact (hj.sub' hr).sub' hl

private lemma step_transform {g : ℝ → ℂ} {s : ℂ} (hg : MellinConvergent g (1 - s)) (b : ℂ) :
    HasMellin (step b g) (1 - s) ((1 - b * (1/2 : ℂ)^(s-1)) * mellin g (1 - s)) := by
  have h := (MellinConvergent.comp_mul_left (a := 1/2) (by norm_num)).2 hg
  have h' := hasMellin_const_smul h b
  obtain ⟨hi,he⟩ := hasMellin_sub hg h'.1
  refine ⟨hi, he.trans ?_⟩
  rw [h'.2, mellin_comp_mul_left g _ (by norm_num : (0 : ℝ) < 1/2), neg_sub]
  push_cast
  simp only [smul_eq_mul]
  ring

private def multiplier (s : ℂ) := (1 - (1/2 : ℂ)^s) * (1 - (1/2 : ℂ)^(s-1))

private lemma test_transform {s : ℂ} (hs : 3 < s.re) :
    HasMellin (test K) (1 - s) (multiplier s * ray (rem (coeff K) 0) (1 - s)) := by
  have h := step_transform (base_conv K hs) 1
  obtain ⟨hi,he⟩ := step_transform h.1 (1/2)
  refine ⟨hi, he.trans ?_⟩
  have heq : (1/2 : ℂ) * (1/2 : ℂ)^(s-1) = (1/2 : ℂ)^s := by
    rw [cpow_sub _ _ (by norm_num : (1/2 : ℂ) ≠ 0), cpow_one]
    ring
  rw [h.2, heq, one_mul, multiplier, mul_assoc, ray_eq]
  rfl

set_option maxHeartbeats 650000 in
private lemma test_loc : LocallyIntegrableOn (test K) (Set.Ioi 0) := by
  have h := (test_transform K (s := 4) (by norm_num)).1
  unfold MellinConvergent at h
  have hc : ContinuousOn (fun x : ℝ => (x : ℂ)^4) (Set.Ioi 0) := (continuous_ofReal.pow 4).continuousOn
  have hg := h.locallyIntegrableOn.mul_continuousOn hc isOpen_Ioi.isLocallyClosed
  have he : (fun x : ℝ => ((x : ℂ) ^ (1 - 4 - 1 : ℂ) • test K x) * (x : ℂ)^4) = test K := by
    ext x : 1
    by_cases hx : x = 0
    · simp [test, step, base, hx]
    have hn := ofReal_ne_zero.mpr hx
    rw [smul_eq_mul, show (1-4-1 : ℂ) = -(↑(4 : ℕ) : ℂ) by norm_num,
      cpow_neg, cpow_natCast]
    field_simp
  rw [he] at hg
  exact hg

private lemma multiplier_ne {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    multiplier s ≠ 0 := by
  have hpow (z : ℂ) : ‖(1/2 : ℂ)^z‖ = (1/2 : ℝ)^z.re := by
    simpa using norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 1/2) z
  apply mul_ne_zero
  · apply sub_ne_zero.mpr
    intro he
    have h := hpow s
    rw [← he, norm_one] at h
    exact (Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) h₀).ne h.symm
  · apply sub_ne_zero.mpr
    intro he
    have h := hpow (s-1)
    rw [← he, norm_one, sub_re, one_re, ← neg_sub, Real.rpow_neg (by norm_num)] at h
    have heq := congrArg Inv.inv h
    rw [inv_one, inv_inv] at heq
    exact (Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
      (sub_pos.mpr h₁)).ne heq.symm

#print axioms test_transform
#print axioms multiplier_ne

private theorem multiplied_ode {F A : ℂ → ℂ} {θ : ℝ} (ht : θ < 1)
    (hF : Differentiable ℂ F)
    (hA : DifferentiableOn ℂ A {s | θ < s.re})
    (hn : F 4 ≠ 0)
    (he : ∀ s : ℂ, 3 < s.re → multiplier s * deriv F s = -(A s * F s))
    {w : ℂ} (hw : θ < w.re) (hm : multiplier w ≠ 0) : F w ≠ 0 := by
  let U := {s : ℂ | θ < s.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_gt reCLM.isLinear θ).isPreconnected
  have h4 : (4 : ℂ) ∈ U := by change θ < (4 : ℂ).re; norm_num; linarith
  have hM : Differentiable ℂ multiplier := by
    unfold multiplier
    have h : (1/2 : ℂ) ≠ 0 := by norm_num
    intro z
    have hi := (hasDerivAt_id' z).differentiableAt
    exact ((hi.const_cpow (.inl h)).const_sub 1).mul
      (((hi.sub_const 1).const_cpow (.inl h)).const_sub 1)
  have h₁ : AnalyticOnNhd ℂ (fun z => multiplier z * deriv F z) U :=
    fun s _ => (hM.analyticAt s).mul (hF.analyticAt s).deriv
  have h₂ : AnalyticOnNhd ℂ (fun s => -(A s * F s)) U :=
    fun s hs => ((hA.analyticOnNhd ho s hs).mul (hF.analyticAt s)).neg
  have hoe : Set.EqOn (fun z => multiplier z * deriv F z) (fun s => -(A s * F s)) U := by
    apply h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hc h4
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (3 : ℝ) < (4 : ℂ).re by norm_num))] with z hz
    exact he z hz
  intro hzero
  have hgood : ∀ᶠ z in 𝓝 w, z ∈ U ∧ multiplier z ≠ 0 :=
    (show ∀ᶠ z in 𝓝 w, z ∈ U from ho.mem_nhds hw).and (hM.continuous.continuousAt.eventually_ne hm)
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp hgood
  have hp : DifferentiableOn ℂ (fun z => A z / multiplier z) (Metric.ball w r) :=
    (hA.mono fun z hz => (hsub hz).1).div hM.differentiableOn (fun z hz => (hsub hz).2)
  obtain ⟨P, hP⟩ := hp.isExactOn_ball
  let G (z : ℂ) := exp (P z) * F z
  have hg : ∀ z ∈ Metric.ball w r, HasDerivAt G 0 z := by
    intro z hz
    have hmul := (hP z hz).cexp.mul (hF z).hasDerivAt
    obtain ⟨hu,hne⟩ := hsub hz
    have hd : deriv F z = -(A z * F z) / multiplier z := by
      rw [eq_div_iff hne, mul_comm]
      exact hoe hu
    rw [hd] at hmul
    convert hmul using 1
    ring
  have heq : F =ᶠ[𝓝 w] (fun _ => 0) := by
    filter_upwards [Metric.ball_mem_nhds w hr] with z hz
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball w r).isPreconnected
      (show DifferentiableOn ℂ G (Metric.ball w r) from
        fun y hy => (hg y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hg y hy).deriv) hz (Metric.mem_ball_self hr)
    simpa [G, hzero, exp_ne_zero] using hconst
  have hF' : AnalyticOnNhd ℂ F U := fun z _ => hF.analyticAt z
  exact hn (hF'.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc
    (show w ∈ U from hw) heq h4)

/-- Weights for the interval (X/4,X]. The upper branch is evaluated only at n≤X. -/
def tent (X : ℝ) (n : ℕ) : ℝ :=
  if X/2 < n then (n : ℝ)⁻¹ - X⁻¹ else
  if X/4 < n then 2/X - 1/(2*(n : ℝ)) else 0

def shell (X : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, numberFieldMangoldt K n * tent X n) - Real.log 2 / 2

theorem tent_nonneg {X : ℝ} {n : ℕ} (h₁ : 1 ≤ n) (h₂ : (n : ℝ) ≤ X) : 0 ≤ tent X n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from h₁)
  have hx := hp.trans_le h₂
  unfold tent
  split
  · exact sub_nonneg.mpr (inv_anti₀ hp h₂)
  split
  · rename_i h
    apply sub_nonneg.mpr
    rw [div_le_div_iff₀ (by positivity) hx]
    linarith
  · exact le_rfl

private lemma smooth_extend {x X : ℝ} (hx : 0 ≤ x) (h : x ≤ X) :
    smooth K x = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      numberFieldMangoldt K n * (if (n : ℝ) ≤ x then (n : ℝ)⁻¹ - x⁻¹ else 0) := by
  let f (n : ℕ) := numberFieldMangoldt K n * (if (n : ℝ) ≤ x then (n : ℝ)⁻¹ - x⁻¹ else 0)
  have he : smooth K x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    unfold f
    rw [ite_eq_left ((Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hn).2)]
  rw [he]
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono h))
  intro n hn hnot
  have hg : ¬ (n : ℝ) ≤ x := fun h' =>
    hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,Nat.le_floor h'⟩)
  simp [f,hg]

/-- Exact cancellation of all coefficients up to X/4 and of the centering constant. -/
theorem shell_eq (c : ℝ) {X : ℝ} (hx : 0 < X) :
    shell K X = remainder K c X - (3/2) * remainder K c (X/2) +
      (1/2) * remainder K c (X/4) := by
  have hs : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, numberFieldMangoldt K n * tent X n) =
      smooth K X - (3/2) * smooth K (X/2) + (1/2) * smooth K (X/4) := by
    rw [smooth_extend K (X := X) (x := X/2) (by positivity) (by linarith),
      smooth_extend K (X := X) (x := X/4) (by positivity) (by linarith), smooth,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold tent
    split_ifs <;> first | linarith | (simp only [div_eq_mul_inv, mul_inv]; ring)
  have hl : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  unfold shell remainder
  rw [hs, Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div hx.ne' (by norm_num : (4 : ℝ) ≠ 0), hl]
  ring

private lemma test_eq {X : ℝ} (hx : 4 < X) : test K X = (shell K X : ℂ) := by
  rw [shell_eq K 0 (by linarith)]
  simp only [test, step, base, show (1/2 : ℝ)*X = X/2 by ring,
    show (1/2 : ℝ)*(X/2) = X/4 by ring,
    Set.indicator_of_mem (show X ∈ Set.Ioi (1 : ℝ) by change 1 < X; linarith),
    Set.indicator_of_mem (show X/2 ∈ Set.Ioi (1 : ℝ) by change 1 < X/2; linarith),
    Set.indicator_of_mem (show X/4 ∈ Set.Ioi (1 : ℝ) by change 1 < X/4; linarith)]
  rw [← ofReal_zero, rem_eq, rem_eq, rem_eq]
  push_cast
  ring

private def drive (s : ℂ) := s*(s-1)*mellin (test K) (1-s) + multiplier s

private theorem drive_diff {θ : ℝ} (h : shell K =O[atTop] (· ^ (θ - 1) : ℝ → ℝ)) :
    DifferentiableOn ℂ (drive K) {s | θ < s.re} := by
  intro s hs
  change θ < s.re at hs
  have ht : test K =O[atTop] (· ^ (-(1-θ)) : ℝ → ℝ) := by
    rw [neg_sub, isBigO_iff]
    obtain ⟨C,hC⟩ := isBigO_iff.mp h
    refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_gt_atTop 4] with x hx hx4
    rw [test_eq K hx4, norm_real]
    exact hx
  have hb : test K =O[𝓝[>] 0] (· ^ (-((1-s).re-1)) : ℝ → ℝ) := by
    apply isBigO_iff.mpr
    refine ⟨1, ?_⟩
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with x hx
    change x < 1 at hx
    have h₁ : ¬ 1 < x := by linarith
    have h₂ : ¬ 1 < 1/2*x := by linarith
    have h₃ : ¬ 1 < 1/2*(1/2*x) := by linarith
    simp only [test, step, base, Set.indicator, Set.mem_Ioi, h₁, h₂, h₃, ↓reduceIte]
    simp
  have hd := mellin_differentiableAt_of_isBigO_rpow (test_loc K) ht
    (s := 1-s) (by simp; linarith) hb (by linarith)
  have hi := (hasDerivAt_id' s).differentiableAt
  have hM : DifferentiableAt ℂ multiplier s := by
    have hn : (1/2 : ℂ) ≠ 0 := by norm_num
    exact ((hi.const_cpow (.inl hn)).const_sub 1).mul
      (((hi.sub_const 1).const_cpow (.inl hn)).const_sub 1)
  exact (((hi.mul (hi.sub_const 1)).mul (hd.comp s (hi.const_sub 1))).add hM).differentiableWithinAt

/-- The compact one-window estimate rules out every zero in the open strip to
the right of θ, even without a choice or an estimate of the Abel center. -/
theorem zero_free_of_shell {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {θ : ℝ} (h : shell K =O[atTop] (· ^ (θ - 1) : ℝ → ℝ))
    {w : ℂ} (hw : θ < w.re) (h₀ : 0 < w.re) (h₁ : w.re < 1) : Z w ≠ 0 := by
  obtain ⟨F,hF,he⟩ := exists_entire_dedekind_regularization hZ
  have hn : F 4 ≠ 0 := by
    rw [he _ (by norm_num), hZ.2 _ (by norm_num)]
    exact mul_ne_zero (by norm_num)
      (dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K (s := 4) (by norm_num)).1
  have hmain : ∀ s : ℂ, 3 < s.re → multiplier s * deriv F s = -(drive K s * F s) := by
    intro s hs
    have ht := transform (Nat.cast_nonneg (Module.finrank ℚ K)) (fun n => (coeff_bounds K n).2) 0 hs
    rw [fieldSeries K hZ he s hs, ← ht, drive, (test_transform K hs).2, regularPart]
    ring
  have hf := multiplied_ode (hw.trans h₁) hF (drive_diff K h) hn hmain hw (multiplier_ne h₀ h₁)
  intro hz
  apply hf
  have hne : w ≠ 1 := by rintro rfl; norm_num at h₁
  rw [he w hne, hz, mul_zero]

theorem rh_of_shell (h : ∀ ε : ℝ, 0 < ε →
    shell K =O[atTop] (· ^ ((1/2 + ε) - 1) : ℝ → ℝ)) : DedekindZetaRH K := by
  obtain ⟨Z,hZ,hreflect⟩ := exists_dedekind_continuation_with_reflection K
  have hr (w : ℂ) (hlo : 1/2 < w.re) (hhi : w.re < 1) (hz : Z w = 0) : False := by
    let ε := (w.re - 1/2)/2
    exact zero_free_of_shell K hZ (h ε (by unfold ε; linarith)) (by unfold ε; linarith)
      (by linarith) hhi hz
  apply (dedekindZetaRH_iff_strip hZ).2
  intro w hlo hhi hz
  refine le_antisymm (le_of_not_gt (fun h => hr w h hhi hz)) ?_
  by_contra! hw
  exact hr (1 - conj w) (by simp; linarith) (by simp; linarith) (hreflect w hlo hhi hz)

theorem zero_forces_shell_oscillation {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {θ : ℝ} {w : ℂ} (hw : θ < w.re) (h₀ : 0 < w.re) (h₁ : w.re < 1)
    (hz : Z w = 0) (B : ℝ) :
    ∃ᶠ X : ℝ in atTop, B * X ^ (θ - 1) < |shell K X| := by
  intro h
  refine zero_free_of_shell K hZ (θ := θ) ?_ hw h₀ h₁ hz
  refine isBigO_iff.mpr ⟨B, ?_⟩
  filter_upwards [h, eventually_ge_atTop 0] with x hx hx0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact le_of_not_gt hx

#print axioms zero_forces_shell_oscillation
#print axioms tent_nonneg
#print axioms shell_eq
#print axioms zero_free_of_shell
#print axioms rh_of_shell

end FieldTarget.Abel
