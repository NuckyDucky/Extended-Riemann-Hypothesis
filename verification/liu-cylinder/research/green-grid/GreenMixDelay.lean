import GreenMixBasic

noncomputable section
namespace GreenMix
open Complex MeasureTheory Set Filter

private def lag (t : ℝ) (g : ℝ → ℝ) (x : ℝ) := if t < x then g (x-t) else 0

private theorem lag_meas {g : ℝ → ℝ} (hg : Measurable g) (t : ℝ) :
    Measurable (lag t g) :=
  Measurable.ite measurableSet_Ioi (hg.comp (measurable_id.sub_const t)) measurable_const

private theorem lag_bound {g : ℝ → ℝ} {t B : ℝ} (ht : 0 ≤ t)
    (hb : ∀ u : ℝ, 0 ≤ u → |g u| ≤ B * Real.exp (2*u)) (x : ℝ) (_hx : 0 ≤ x) :
    |lag t g x| ≤ B * Real.exp (2*x) := by
  have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (hb 0 le_rfl)
  unfold lag
  split
  · exact (hb _ (by linarith)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hB)
  · rw [abs_zero]; positivity

private theorem lap_int {g : ℝ → ℝ} {B : ℝ} (hg : Measurable g)
    (hb : ∀ u : ℝ, 0 ≤ u → |g u| ≤ B * Real.exp (2*u)) {s : ℂ} (hs : 2 < s.re) :
    IntegrableOn (fun x : ℝ => (g x : ℂ) * cexp (-s*x)) (Ioi (0 : ℝ)) := by
  refine ((integrableOn_exp_mul_Ioi (show 2-s.re < 0 by linarith) 0).const_mul B).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  apply (mul_le_mul_of_nonneg_right (hb x (le_of_lt hx)) (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,← Real.exp_add]
  ring_nf

private theorem lag_lap {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (s : ℂ) :
    (∫ x in Ioi (0 : ℝ), (lag t g x : ℂ) * cexp (-s*x)) =
    cexp (-(t:ℂ)*s) * ∫ x in Ioi (0 : ℝ), (g x : ℂ) * cexp (-s*x) := by
  rw [← integral_const_mul,← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi,← integral_add_right_eq_self _ t]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : 0 < x
  · have ht' : t < x+t := by linarith
    rw [indicator_of_mem (show x+t ∈ Ioi (0:ℝ) from by exact show 0 < x+t by linarith),
      indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx)]
    simp only [lag,ite_eq_left ht',add_sub_cancel_right,ofReal_add]
    rw [show -s * ((x:ℂ)+t) = -(t:ℂ)*s + -s*x by ring,Complex.exp_add]
    ring
  · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx)]
    simp [Set.indicator,lag,show ¬ t < x+t by linarith]

private theorem pos_int {g : ℝ → ℝ} {B a b : ℝ} (hg : Measurable g)
    (hb : ∀ u : ℝ, 0 ≤ u → |g u| ≤ B * Real.exp (2*u)) (ha : 0 ≤ a) :
    IntegrableOn (fun x => max (g x) 0) (Icc a b) := by
  have h : Continuous (fun x : ℝ => B * Real.exp (2*x)) := by fun_prop
  refine (h.integrableOn_Icc (a := a) (b := b)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hb x (ha.trans hx.1))

private theorem area_step {g : ℝ → ℝ} {B a b c t : ℝ} (hg : Measurable g)
    (hb : ∀ u : ℝ, 0 ≤ u → |g u| ≤ B * Real.exp (2*u))
    (hc : 0 ≤ c) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    area (fun x => g x + c * lag t g x) (a+t) b ≤ (1+c) * area g a b := by
  have hi := pos_int (b := b) hg hb (add_nonneg ha ht)
  have hj := pos_int (b := b) (lag_meas hg t) (lag_bound ht hb) (add_nonneg ha ht)
  have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] (fun x => max (g x) 0) :=
    Eventually.of_forall fun _ => le_max_right _ _
  have h1 : area g (a+t) b ≤ area g a b :=
    setIntegral_mono_set (pos_int hg hb ha) hn
      (Eventually.of_forall fun x hx => ⟨by linarith [hx.1],hx.2⟩)
  have h2 : area (lag t g) (a+t) b ≤ area g a b := by
    have he : area (lag t g) (a+t) b ≤ area g a (b-t) := by
      unfold area
      rw [← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Icc,
        ← integral_add_right_eq_self _ t]
      have hi' := (integrable_indicator_iff measurableSet_Icc).mpr hj
      have hj' := (integrable_indicator_iff measurableSet_Icc).mpr (pos_int (b := b-t) hg hb ha)
      refine integral_mono (hi'.comp_add_right t) hj' fun x => ?_
      have eq : x+t ∈ Icc (a+t) b ↔ x ∈ Icc a (b-t) := by
        simp only [mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      simp only [indicator,eq,lag,add_sub_cancel_right]
      split_ifs <;> simp
    exact he.trans (setIntegral_mono_set (pos_int hg hb ha) hn
      (Eventually.of_forall fun x hx => ⟨hx.1,by linarith [hx.2]⟩))
  have bound (x : ℝ) : max (g x+c*lag t g x) 0 ≤ max (g x) 0 + c*max (lag t g x) 0 :=
    max_le (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_left _ _) hc))
      (add_nonneg (le_max_right _ _) (mul_nonneg hc (le_max_right _ _)))
  have hsum := hi.add (hj.const_mul c)
  have hm : Measurable (fun x => g x + c*lag t g x) := hg.add ((lag_meas hg t).const_mul c)
  have hf : IntegrableOn (fun x => max (g x+c*lag t g x) 0) (Icc (a+t) b) := by
    refine hsum.mono' (hm.max measurable_const).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact bound x
  refine (integral_mono hf hsum bound).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (hj.const_mul c), integral_const_mul,add_mul,one_mul]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hc)

theorem Delay.effect {A : ℂ → ℂ} (h : Delay A) :
    ∃ T C : ℝ, 0 ≤ T ∧ 0 < C ∧ ∀ {g : ℝ → ℝ} {Φ : ℂ → ℂ} {B : ℝ},
      Signal g Φ → (∀ u : ℝ, 0 ≤ u → |g u| ≤ B * Real.exp (2*u)) →
      ∃ v : ℝ → ℝ, Signal v (fun s => A s * Φ s) ∧
        (∀ u : ℝ, 0 ≤ u → |v u| ≤ (C*B) * Real.exp (2*u)) ∧
        ∀ U V : ℝ, 0 ≤ U → area v (U+T) V ≤ C * area g U V := by
  induction h with
  | one =>
    refine ⟨0,1,le_rfl,one_pos,?_⟩
    intro g Φ B hg hb
    exact ⟨g,by simpa using hg,by simpa using hb,by simp⟩
  | @step A prev c t hc ht ih =>
    obtain ⟨T,C,hT,hC,H⟩ := ih
    refine ⟨T+t,(1+c)*C,add_nonneg hT ht,by positivity,?_⟩
    intro g Φ B hg hb
    obtain ⟨v,hv,hb',ha⟩ := H hg hb
    have hm := lag_meas hv.meas t
    have hl := lag_bound ht hb'
    have growth (u : ℝ) (hu : 0 ≤ u) :
        |v u + c*lag t v u| ≤ (1+c)*C*B*Real.exp (2*u) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hc]
      exact (add_le_add (hb' u hu) (mul_le_mul_of_nonneg_left (hl u hu) hc)).trans_eq (by ring)
    refine ⟨fun u => v u+c*lag t v u,⟨hv.meas.add (hm.const_mul c),⟨_,growth⟩,?_⟩,growth,?_⟩
    · intro s hs
      simp only [ofReal_add,ofReal_mul,add_mul,mul_assoc]
      rw [integral_add (lap_int hv.meas hb' hs) ((lap_int hm hl hs).const_mul (c:ℂ)),
        integral_const_mul,lag_lap ht,← hv.laplace s hs]
      ring
    · intro U V hu
      rw [← add_assoc,mul_assoc]
      exact (area_step hv.meas hb' hc ht (add_nonneg hu hT)).trans
        (mul_le_mul_of_nonneg_left (ha U V hu) (by positivity))

#print axioms Delay.effect
end GreenMix

