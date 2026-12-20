import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Oscillation of a first-order Abel remainder
I work with arbitrary complex coefficients of at most linear growth.
The pole is removed before applying the holomorphic differential equation.
-/
noncomputable section
namespace AbelOscillation
open MeasureTheory Filter Complex Asymptotics
open scoped Topology

def pref (f : ℕ → ℂ) (x : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n

def down (f : ℕ → ℂ) (n : ℕ) := f n / n

def rem (f : ℕ → ℂ) (c : ℂ) (x : ℝ) :=
  pref (down f) x - pref f x * (x : ℂ)⁻¹ - Real.log x - c

def ray (g : ℝ → ℂ) (z : ℂ) :=
  ∫ x in Set.Ioi (1 : ℝ), g x * (x : ℂ) ^ (z - 1)

def ExistsRay (g : ℝ → ℂ) (z : ℂ) :=
  IntegrableOn (fun x => g x * (x : ℂ) ^ (z - 1)) (Set.Ioi (1 : ℝ))

private lemma cut_eq (g : ℝ → ℂ) (z : ℂ) :
    (fun x : ℝ => (x : ℂ) ^ (z - 1) • (Set.Ioi 1).indicator g x) =
    (Set.Ioi (1 : ℝ)).indicator (fun x => g x * (x : ℂ) ^ (z - 1)) := by
  ext x : 1
  by_cases h : 1 < x <;> simp [Set.indicator, h, mul_comm]

private lemma ray_eq (g : ℝ → ℂ) :
    ray g = mellin ((Set.Ioi 1).indicator g) := by
  ext z : 1
  unfold ray mellin
  rw [cut_eq, setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr
    (Set.Ioi_subset_Ioi zero_le_one)]

private lemma ray_aux {g : ℝ → ℂ} {r : ℝ} {z : ℂ}
    (hc : LocallyIntegrableOn g (Set.Ioi 0)) (ho : g =O[atTop] (· ^ r : ℝ → ℝ))
    (hz : z.re < -r) :
    ExistsRay g z ∧ ExistsRay (fun x => Real.log x • g x) z ∧
      HasDerivAt (ray g) (ray (fun x => Real.log x • g x) z) z := by
  let G := (Set.Ioi (1 : ℝ)).indicator g
  have hloc : LocallyIntegrableOn G (Set.Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro k hk hcomp
    apply (hc.integrableOn_compact_subset hk hcomp).indicator measurableSet_Ioi
  have htop : G =O[atTop] (· ^ (- -r) : ℝ → ℝ) := by
    rw [neg_neg]
    exact ho.congr' (by filter_upwards [eventually_gt_atTop 1] with x hx
                        exact (Set.indicator_of_mem hx g).symm) EventuallyEq.rfl
  have hbot : G =O[𝓝[>] 0] (· ^ (-(z.re-1)) : ℝ → ℝ) := by
    apply isBigO_iff.mpr
    refine ⟨1, ?_⟩
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with x hx
    simp [G, not_lt.mpr (le_of_lt hx)]
  have he (f : ℝ → ℂ) (h : MellinConvergent ((Set.Ioi 1).indicator f) z) : ExistsRay f z := by
    rw [MellinConvergent, cut_eq, IntegrableOn, integrable_indicator_iff measurableSet_Ioi,
      IntegrableOn, Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr
        (Set.Ioi_subset_Ioi zero_le_one)] at h
    exact h
  have h := mellin_hasDerivAt_of_isBigO_rpow hloc htop hz hbot (by linarith)
  have hs : (fun t => Real.log t • G t) =
      (Set.Ioi 1).indicator (fun t => Real.log t • g t) := by
    ext x : 1
    by_cases h : 1 < x <;> simp [G, Set.indicator, h]
  rw [hs] at h
  rw [ray_eq, ray_eq]
  exact ⟨he _ (mellinConvergent_of_isBigO_rpow hloc htop hz hbot (by linarith)), he _ h.1, h.2⟩

private lemma pref_loc (f : ℕ → ℂ) : LocallyIntegrableOn (pref f) (Set.Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k hk hcomp
  obtain ⟨b, hb⟩ := hcomp.bddAbove
  have hi : IntegrableOn (fun _ => (1 : ℂ)) (Set.Icc 0 b) :=
    continuousOn_const.integrableOn_Icc
  have h := integrableOn_mul_sum_Icc f (m := 1) le_rfl hi
  simp only [one_mul] at h
  exact h.mono_set (fun x hx => ⟨le_of_lt (hk hx), hb hx⟩)

private lemma rem_loc (f : ℕ → ℂ) (c : ℂ) : LocallyIntegrableOn (rem f c) (Set.Ioi 0) := by
  have hl : ContinuousOn (fun x : ℝ => (Real.log x : ℂ)) (Set.Ioi 0) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)
  have hi : ContinuousOn (fun x : ℝ => (x : ℂ)⁻¹) (Set.Ioi 0) :=
    continuous_ofReal.continuousOn.inv₀ fun x hx => ofReal_ne_zero.mpr (ne_of_gt hx)
  exact (((pref_loc (down f)).sub ((pref_loc f).mul_continuousOn hi isOpen_Ioi.isLocallyClosed)).sub
    (hl.locallyIntegrableOn measurableSet_Ioi)).sub
    (continuousOn_const.locallyIntegrableOn measurableSet_Ioi)

private lemma ray_one {z : ℂ} (hz : z.re < 0) :
    ray (fun _ => 1) z = -(z⁻¹) := by
  unfold ray
  simp only [one_mul]
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one, sub_add_cancel,
    ofReal_one, one_cpow, neg_div, one_div]

private lemma ray_log {z : ℂ} (hz : z.re < 0) :
    ExistsRay (fun _ => 1) z ∧ ExistsRay (fun x => (Real.log x : ℂ)) z ∧
      ray (fun x => (Real.log x : ℂ)) z = 1 / z^2 := by
  have h := ray_aux (g := fun _ => 1) (r := 0) (z := z)
    (continuousOn_const.locallyIntegrableOn measurableSet_Ioi)
    (isBigO_of_le _ (by simp)) (by simpa)
  simp only [real_smul, mul_one] at h
  refine ⟨h.1, h.2.1, ?_⟩
  have hn : z ≠ 0 := by rintro rfl; norm_num at hz
  have hd : HasDerivAt (ray fun _ => 1) (-(-1 / z^2)) z := by
    apply ((hasDerivAt_id' z).inv hn).neg.congr_of_eventuallyEq
    filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds hz)] with x hx
    exact ray_one hx
  rw [h.2.2.unique hd]
  ring

private lemma growth {f : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ n, ‖f n‖ ≤ D * n) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ‖f n‖) ≤ D * (N : ℝ)^2 := by
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, D * (N : ℝ) := Finset.sum_le_sum fun n hn =>
      (hf n).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hn).2) hD)
    _ = _ := by simp [Nat.card_Icc]; ring

private lemma pref_transform {f : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ n, ‖f n‖ ≤ D * n) {s : ℂ} (hs : 2 < s.re) :
    ExistsRay (pref f) (-s) ∧ LSeries f s = s * ray (pref f) (-s) := by
  constructor
  · have hg : pref f =O[atTop] (· ^ (2 : ℝ) : ℝ → ℝ) := by
      apply isBigO_iff.mpr
      refine ⟨D, ?_⟩
      filter_upwards [eventually_ge_atTop 0] with x hx
      rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg x)]
      exact (norm_sum_le _ _).trans ((growth hD hf _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hx) 2) hD))
    exact (ray_aux (z := -s) (pref_loc f) hg (by simpa)).1
  · unfold ray pref
    rw [show -s - 1 = -(s + 1) by ring]
    apply LSeries_eq_mul_integral' f (r := 2) (by norm_num) hs
    refine isBigO_of_le' (c := D) _ fun n => ?_
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact growth hD hf n

private lemma shift (f : ℕ → ℂ) (s : ℂ) : LSeries (down f) (s-1) = LSeries f s := by
  unfold LSeries
  apply tsum_congr
  intro n
  by_cases h : n = 0
  · simp [LSeries.term_def, h]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h
  simp only [LSeries.term_def, h, ↓reduceIte, down, cpow_sub _ _ hn, cpow_one]
  field_simp

private lemma ray_scale (f : ℕ → ℂ) (s : ℂ) :
    (fun x : ℝ => pref f x * (x : ℂ)⁻¹ * (x : ℂ) ^ (1 - s - 1)) =ᵐ[volume.restrict (Set.Ioi 1)]
      (fun x => pref f x * (x : ℂ) ^ (-s - 1)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hn := ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
  rw [show 1 - s - 1 = -s by ring, cpow_sub _ _ hn, cpow_one]
  ring

def regularPart (f : ℕ → ℂ) (c s : ℂ) :=
  s * (s - 1) * ray (rem f c) (1 - s) + 1 + c * s

/-- The transform recovers the full L-series after the simple pole is restored. -/
theorem transform {f : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ n, ‖f n‖ ≤ D * n) (c : ℂ) {s : ℂ} (hs : 3 < s.re) :
    regularPart f c s = LSeries f s - 1 / (s - 1) := by
  have hd : ∀ n, ‖down f n‖ ≤ D * n := by
    intro n
    by_cases hn : n = 0
    · simp [hn, down]
    rw [down, norm_div, norm_natCast]
    exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)).trans (hf n)
  obtain ⟨hi,ha⟩ := pref_transform hD hf (s := s) (by linarith)
  obtain ⟨hj,hb⟩ := pref_transform hD hd (s := s - 1) (by simp; linarith)
  rw [shift, neg_sub] at hb
  rw [neg_sub] at hj
  have hz : (1 - s).re < 0 := by simp; linarith
  obtain ⟨hk,hl,hm⟩ := ray_log hz
  have hx : ray (rem f c) (1-s) = ray (pref (down f)) (1-s) -
      ray (pref f) (-s) - ray (fun x => (Real.log x : ℂ)) (1-s) - c * ray (fun _ => 1) (1-s) := by
    unfold ray rem
    unfold ExistsRay at hi hj hk hl
    simp only [sub_mul]
    simp only [one_mul] at hk ⊢
    have he := ray_scale f s
    have hr := hi.congr he.symm
    rw [integral_sub ((hj.sub' hr).sub' hl) (hk.const_mul c), integral_sub (hj.sub' hr) hl,
      integral_sub hj hr, integral_congr_ae he, integral_const_mul]
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  rw [regularPart, hx, hm, ray_one hz,
    show ray (pref f) (-s) = LSeries f s / s by rw [ha, mul_div_cancel_left₀ _ h0],
    show ray (pref (down f)) (1-s) = LSeries f s / (s-1) by rw [hb, mul_div_cancel_left₀ _ h1], show 1-s = -(s-1) by ring]
  field_simp
  ring

#print axioms transform

private lemma regularPart_diff {f : ℕ → ℂ} {c : ℂ} {θ : ℝ}
    (h : rem f c =O[atTop] (· ^ (θ - 1) : ℝ → ℝ)) :
    DifferentiableOn ℂ (regularPart f c) {s | θ < s.re} := by
  intro s hs
  change θ < s.re at hs
  have hr := (ray_aux (z := 1 - s) (rem_loc f c) h (by simp; linarith)).2.2.differentiableAt
  have hId := (hasDerivAt_id' s).differentiableAt
  have hd := hr.comp s (hId.const_sub 1)
  simp only [Function.comp_def] at hd
  unfold regularPart
  apply DifferentiableAt.differentiableWithinAt
  exact (((hId.mul (hId.sub_const 1)).mul hd).add_const 1).add
    (hId.const_mul c)

/-- An initial ODE on an open right-hand strip extends across any putative zero.
A local integrating factor then forces a zero to persist on a disk. -/
theorem ode_nonzero {F A : ℂ → ℂ} {θ : ℝ} (ht : θ < 1)
    (hF : Differentiable ℂ F)
    (hA : DifferentiableOn ℂ A {s | θ < s.re})
    (hn : F 4 ≠ 0)
    (he : ∀ s : ℂ, 3 < s.re → deriv F s = -(A s * F s)) :
    ∀ w : ℂ, θ < w.re → F w ≠ 0 := by
  let U := {s : ℂ | θ < s.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_gt reCLM.isLinear θ).isPreconnected
  have h4 : (4 : ℂ) ∈ U := by change θ < (4 : ℂ).re; norm_num; linarith
  have h₁ : AnalyticOnNhd ℂ (deriv F) U := fun s _ => (hF.analyticAt s).deriv
  have h₂ : AnalyticOnNhd ℂ (fun s => -(A s * F s)) U :=
    fun s hs => ((hA.analyticOnNhd ho s hs).mul (hF.analyticAt s)).neg
  have hoe : Set.EqOn (deriv F) (fun s => -(A s * F s)) U := by
    apply h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hc h4
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (show (3 : ℝ) < (4 : ℂ).re by norm_num))] with z hz
    exact he z hz
  intro w hw hzero
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho w hw
  obtain ⟨P, hP⟩ := (hA.mono hsub).isExactOn_ball
  let G (z : ℂ) := exp (P z) * F z
  have hg : ∀ z ∈ Metric.ball w r, HasDerivAt G 0 z := by
    intro z hz
    have hmul := (hP z hz).cexp.mul (hF z).hasDerivAt
    rw [hoe (hsub hz)] at hmul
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

#print axioms ode_nonzero


/-- Only the initial half-plane identity and the arithmetic estimate are needed. -/
theorem zero_free {F : ℂ → ℂ} {f : ℕ → ℂ} {c : ℂ} {D θ : ℝ} (ht : θ < 1)
    (hD : 0 ≤ D) (hf : ∀ n, ‖f n‖ ≤ D * n)
    (hF : Differentiable ℂ F) (hn : F 4 ≠ 0)
    (hseries : ∀ s : ℂ, 3 < s.re →
      deriv F s = -((LSeries f s - 1 / (s - 1)) * F s))
    (h : rem f c =O[atTop] (· ^ (θ - 1) : ℝ → ℝ)) :
    ∀ w : ℂ, θ < w.re → F w ≠ 0 := by
  apply ode_nonzero ht hF (regularPart_diff h) hn
  intro s hs
  rw [transform hD hf c hs, hseries s hs]

#print axioms zero_free

end AbelOscillation
