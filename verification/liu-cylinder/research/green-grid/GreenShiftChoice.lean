import GreenShiftArea

/-! A finite choice of earlier parents. Each current point uses at most one
saving, with zero as an available alternative. The sign is fixed per window. -/
namespace GreenShiftChoice
open GreenShift GreenShiftArea PrimeHorn FieldTarget SuperZetaResearch.LiuComparison
open MeasureTheory intervalIntegral Finset
noncomputable section

def R (S : Finset ℝ) := ∑ t ∈ S, rho t
def f (g : ℝ → ℝ) (u : ℝ) := max (g u) 0
def cap (g : ℝ → ℝ) (a t u : ℝ) :=
  if a+t ≤ u then min (f g u) (rho t * f g (u-t)) else 0

def best (S : Finset ℝ) (g : ℝ → ℝ) (a u : ℝ) :=
  S.fold max 0 (fun t => cap g a t u)

def cost (S : Finset ℝ) (g : ℝ → ℝ) (a b : ℝ) :=
  ∫ u in a..b, f g u - best S g a u

def Cmin (S : Finset ℝ) (a b : ℝ) :=
  min (cost S exactTraceReading a b) (cost S (fun u => -exactTraceReading u) a b)

theorem capped (g : ℝ → ℝ) (a t u : ℝ) :
    0 ≤ cap g a t u ∧ cap g a t u ≤ f g u := by
  have hn (x) : 0 ≤ f g x := le_max_right _ _
  unfold cap
  split
  · exact ⟨le_min (hn _) (mul_nonneg (rho_pos t).le (hn _)), min_le_left _ _⟩
  · exact ⟨le_rfl, hn _⟩

theorem best_bounds (S : Finset ℝ) (g : ℝ → ℝ) (a u : ℝ) :
    0 ≤ best S g a u ∧ best S g a u ≤ f g u := by
  induction S using Finset.induction_on with
  | empty => exact ⟨le_rfl, le_max_right _ _⟩
  | @insert t S ht ih =>
    rw [best, fold_insert ht]
    exact ⟨le_max_of_le_right ih.1, max_le (capped g a t u).2 ih.2⟩

variable {g : ℝ → ℝ} {a b : ℝ}

private theorem int_f (hg : Measurable g) (he : ∀ u, |g u| = |exactTraceReading u|)
    (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable (f g) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (sextic_side_integrable hg he ha)

private theorem int_cap (hg : Measurable g) (he : ∀ u, |g u| = |exactTraceReading u|)
    (ha : 0 ≤ a) (hab : a ≤ b) (t : ℝ) : IntervalIntegrable (cap g a t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hm : Measurable (cap g a t) := by
    unfold cap f
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((hg.max measurable_const).min (measurable_const.mul
        ((hg.comp (measurable_id.sub measurable_const)).max measurable_const))) measurable_const
  refine Integrable.mono' (sextic_side_integrable hg he ha) hm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun u => by
    rw [Real.norm_of_nonneg (capped g a t u).1]
    exact (capped g a t u).2

private theorem int_best (S : Finset ℝ) (hg : Measurable g)
    (he : ∀ u, |g u| = |exactTraceReading u|) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (best S g a) volume a b := by
  induction S using Finset.induction_on with
  | empty => exact intervalIntegrable_const
  | @insert t S ht ih =>
    have e : best (insert t S) g a = cap g a t ⊔ best S g a := by
      funext u
      rw [best, fold_insert ht]
      rfl
    rw [e]
    have hc := int_cap hg he ha hab t
    exact ⟨Integrable.sup hc.1 ih.1, Integrable.sup hc.2 ih.2⟩

theorem cap_identity (hg : Measurable g) (he : ∀ u, |g u| = |exactTraceReading u|)
    (ha : 0 ≤ a) (hab : a ≤ b) {t : ℝ} (ht : 0 < t) :
    (∫ u in a..b, f g u) - (∫ u in a..b, cap g a t u) = I g a b t := by
  rw [← integral_sub (int_f hg he ha hab) (int_cap hg he ha hab t)]
  let c := min (a+t) b
  have hac : a ≤ c := le_min (by linarith) hab
  have hcb : c ≤ b := min_le_right _ _
  have hi := (int_f hg he ha hac).sub (int_cap hg he ha hac t)
  have hj := hi.symm.trans ((int_f hg he ha hab).sub (int_cap hg he ha hab t))
  rw [← integral_add_adjacent_intervals hi hj]
  unfold I
  apply congrArg₂ (· + ·)
  · apply integral_congr_Ioo_of_le hac
    intro u hu
    have hlt : u < a+t := hu.2.trans_le (min_le_left _ _)
    simp [cap, not_le.mpr hlt, f]
  · apply integral_congr_Ioo_of_le hcb
    intro u hu
    have hlu : a+t ≤ u := by
      rcases lt_or_ge (a+t) b with hl | hl
      · have hcu := hu.1
        rw [show c = a+t from min_eq_left hl.le] at hcu
        exact hcu.le
      · have hcu := hu.1
        rw [show c = b from min_eq_right hl] at hcu
        exact False.elim (lt_asymm hcu hu.2)
    simp only [cap, hlu]
    change f g u - min (f g u) (rho t * f g (u-t)) = max (f g u - rho t * f g (u-t)) 0
    rcases le_total (f g u) (rho t * f g (u-t)) with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

theorem cap_bound (hg : Measurable g) (he : ∀ u, |g u| = |exactTraceReading u|)
    (ha : 0 ≤ a) (hab : a ≤ b) {t : ℝ} (ht : 0 < t) :
    (∫ u in a..b, cap g a t u) ≤ rho t * ∫ u in a..b, f g u := by
  have lo := (side_bounds hg he 1 ha hab ht).1
  rw [signed_disk_volume_eq hg, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← cap_identity hg he ha hab ht] at lo
  unfold f at *
  linarith only [lo]

theorem best_integral (S : Finset ℝ) (hs : ∀ t ∈ S, 0 < t) (hg : Measurable g)
    (he : ∀ u, |g u| = |exactTraceReading u|) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, best S g a u) ≤ R S * ∫ u in a..b, f g u := by
  induction S using Finset.induction_on with
  | empty => simp [best, R]
  | @insert t S ht ih =>
    have hc := int_cap hg he ha hab t
    have hb := int_best S hg he ha hab
    have hi := int_best (insert t S) hg he ha hab
    have hle : (∫ u in a..b, best (insert t S) g a u) ≤
        ∫ u in a..b, cap g a t u + best S g a u := by
      apply integral_mono_on hab hi (hc.add hb)
      intro u _
      rw [best, fold_insert ht]
      exact max_le (le_add_of_nonneg_right (best_bounds S g a u).1)
        (le_add_of_nonneg_left (capped g a t u).1)
    rw [integral_add hc hb] at hle
    rw [R, sum_insert ht, add_mul]
    exact hle.trans (add_le_add (cap_bound hg he ha hab (hs t (mem_insert_self _ _)))
      (ih (fun u hu => hs u (mem_insert_of_mem hu))))

theorem side (S : Finset ℝ) (hs : ∀ t ∈ S, 0 < t) (hg : Measurable g)
    (he : ∀ u, |g u| = |exactTraceReading u|) (sign : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (1-R S) * signedDiskVolume sign g a b ≤ cost S g a b ∧
      cost S g a b ≤ signedDiskVolume sign g a b := by
  rw [signed_disk_volume_eq hg, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, cost,
    integral_sub (int_f hg he ha hab) (int_best S hg he ha hab)]
  change (1-R S) * (∫ u in a..b, f g u) ≤ _ ∧ _ ≤ ∫ u in a..b, f g u
  rw [sub_mul, one_mul]
  exact ⟨sub_le_sub_left (best_integral S hs hg he ha hab) _,
    sub_le_self _ (intervalIntegral.integral_nonneg hab fun u _ => (best_bounds S g a u).1)⟩

theorem bounds (S : Finset ℝ) (hs : ∀ t ∈ S, 0 < t) (hr : R S < 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1-R S)*min (posBlock a b) (negBlock a b) ≤ Cmin S a b ∧
      Cmin S a b ≤ min (posBlock a b) (negBlock a b) := by
  have hp := side S hs sextic_reading_measurable (fun _ => rfl) 1 ha hab
  have hn := side S hs (g := fun u => -exactTraceReading u)
    sextic_reading_measurable.neg (fun u => abs_neg _) (-1) ha hab
  rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr hr.le)]
  exact ⟨min_le_min hp.1 hn.1, min_le_min hp.2 hn.2⟩

#print axioms capped
#print axioms best_bounds
#print axioms cap_identity
#print axioms cap_bound
#print axioms best_integral
#print axioms side
#print axioms bounds
end
end GreenShiftChoice
