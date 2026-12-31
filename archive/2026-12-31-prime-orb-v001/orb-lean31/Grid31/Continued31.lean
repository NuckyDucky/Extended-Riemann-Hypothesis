import Mathlib.Analysis.Complex.RealDeriv
import Grid31
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace OrbContinuous.Sign
open Filter MeasureTheory ProbabilityTheory Set Asymptotics PrimeOrb.Landau Real
open scoped Topology
set_option maxHeartbeats 1200000
variable {s α b : ℝ} {f : ℝ → ℝ}

/-- A real integrable density vanishing beyond T has entire Laplace transform. -/
theorem compact_transform (V : ℝ → ℝ) (hv : Integrable V)
    (T : ℝ) (ht : ∀ x, T < x → V x = 0) : AnalyticOnNhd ℂ (laplace V) univ := by
  have hl : LocallyIntegrableOn V (Ici 0) := hv.locallyIntegrable.locallyIntegrableOn _
  have h (d : ℝ) : V =O[atTop] (fun x => exp (d*x)) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [eventually_gt_atTop T] with x hx
    simp [ht x hx]
  have hn (z : ℂ) : z.re ∈ interior (integrableExpSet delay (part (-V))) :=
    (negative_part hl (h (z.re-1))).inside (by linarith)
  have hp (z : ℂ) : z.re ∈ interior (integrableExpSet delay (part V)) := by
    simpa only [neg_neg] using (negative_part hl.neg (h (z.re-1)).neg_left).inside
      (show z.re-1 < z.re by linarith)
  have e : laplace V = complexMGF delay (part V) - complexMGF delay (part (-V)) :=
    funext fun z => split_transform hl.aestronglyMeasurable.aemeasurable (hp z) (hn z)
  rw [e]
  exact fun z _ => (analyticAt_complexMGF (hp z)).sub (analyticAt_complexMGF (hn z))

theorem err_entire (hs : 0 < s) (hf : Continuous f) (n : ℕ) :
    Differentiable ℂ (fun z => err s f z n) := by
  let V := (cells s n).indicator f
  have hi : Integrable V :=
    (hf.integrableOn_Icc.mono_set Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have ht : ∀ x, time s (n+1) < x → V x = 0 := fun x hx =>
    indicator_of_notMem (fun h : x ∈ cells s n => hx.not_ge h.2.le) _
  have e (z : ℂ) : laplace V z = ∫ x in cells s n, kernel f z x := by
    have eq : (fun x : ℝ => (V x:ℂ)*Complex.exp (-(z*x))) =
        (cells s n).indicator (kernel f z) := by
      ext x
      by_cases h : x ∈ cells s n <;> simp [h,V,kernel]
    have sub : cells s n ⊆ Ici 0 := fun x hx => (time_nonneg hs n).trans hx.1
    unfold laplace
    rw [eq,integral_indicator (show MeasurableSet (cells s n) from measurableSet_Ico),
      Measure.restrict_restrict_of_subset sub]
  intro z
  simp only [err,← e]
  exact DifferentiableAt.sub (by fun_prop) ((compact_transform V hi _ ht z trivial).differentiableAt)

def correction (s : ℝ) (f : ℝ → ℝ) (z : ℂ) := ∑' n, err s f z n

def CellControl (s α : ℝ) (f : ℝ → ℝ) :=
  ∀ z : ℂ, α-1/s < z.re → ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
    ∃ a D : ℝ, α-1/s < a ∧ 0 ≤ D ∧ ∀ w ∈ U, a ≤ w.re ∧
      ∀ n, ∀ x ∈ cells s n, ‖kernel f w (time s n) - kernel f w x‖ ≤
        D * exp ((α-w.re)*time s n) * (x-time s n)

theorem correction_analytic (hs : 0 < s) (hf : Continuous f) (hc : CellControl s α f) :
    AnalyticOnNhd ℂ (correction s f) {z | α-1/s < z.re} := by
  intro z hz
  obtain ⟨U,hu,hz',a,D,ha,hd,H⟩ := hc z hz
  let p := 2 - (α-a)*s
  have hp : 1 < p := by
    have h : α-a < 1/s := by linarith
    unfold p
    linarith [(lt_div_iff₀ hs).mp h]
  have h : Summable (fun n : ℕ => (((n:ℝ)+1)^p)⁻¹) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  suffices DifferentiableOn ℂ (correction s f) U from this.analyticOnNhd hu z hz'
  refine Complex.differentiableOn_tsum_of_summable_norm (F := fun n w => err s f w n)
    (h.mul_left (D*s^2)) (fun n => (err_entire hs hf n).differentiableOn) hu ?_
  intro n w hw
  obtain ⟨hw',hl⟩ := H w hw
  have hi : IntegrableOn (kernel f w) (cells s n) :=
    (Continuous.integrableOn_Icc (by unfold kernel; fun_prop)).mono_set Ico_subset_Icc_self
  refine (err_bound hs f w n (by positivity) hi (hl n)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl hw') (time_nonneg hs n))) hd)
      (pow_le_pow_left₀ (inc_bounds hs n).1 (inc_bounds hs n).2 2)
      (by positivity) (by positivity)).trans ?_
  have h1 : 0 < (n:ℝ)+1 := by positivity
  simp only [p,time,Real.rpow_def_of_pos h1]
  rw [show log ((n:ℝ)+1)*(2-(α-a)*s) =
    (2:ℕ)*log ((n:ℝ)+1) - (α-a)*(s*log ((n:ℝ)+1)) by push_cast; ring,
    Real.exp_sub,Real.exp_natCast_mul,Real.exp_log h1,inv_div,div_pow]
  exact le_of_eq (by ring)

#print axioms compact_transform
#print axioms err_entire
#print axioms correction_analytic

def moved (F A : ℂ → ℂ) (z : ℂ) := (F z + A z) / z

theorem moved_mer {F A : ℂ → ℂ} {p : ℂ} (hm : MeromorphicAt F p)
    (ha : AnalyticAt ℂ A p) : MeromorphicAt (moved F A) p :=
  (hm.add ha.meromorphicAt).div analyticAt_id.meromorphicAt

theorem moved_regular {F A : ℂ → ℂ} {p : ℂ} (hm : MeromorphicAt F p)
    (ha : AnalyticAt ℂ A p) (hp : p ≠ 0) :
    0 ≤ meromorphicOrderAt (moved F A) p ↔ 0 ≤ meromorphicOrderAt F p := by
  rw [(moved_mer hm ha).meromorphicOrderAt_nonneg_iff,hm.meromorphicOrderAt_nonneg_iff]
  constructor
  · rintro ⟨g,hg,he⟩
    refine ⟨fun z => g z*z-A z,(hg.mul analyticAt_id).sub ha,?_⟩
    filter_upwards [he,(eventually_ne_nhds hp).filter_mono nhdsWithin_le_nhds] with z hz hn
    rw [← hz,moved,div_mul_cancel₀ _ hn,add_sub_cancel_right]
  · rintro ⟨g,hg,he⟩
    refine ⟨moved g A,(hg.add ha).div analyticAt_id hp,?_⟩
    filter_upwards [he] with z hz
    simp only [moved,hz]

theorem moved_residue {F A : ℂ → ℂ} {p r : ℂ} (hp : p ≠ 0)
    (ha : AnalyticAt ℂ A p) (hr : Tendsto (fun z => (z-p)*F z) (𝓝[≠] p) (𝓝 r)) :
    Tendsto (fun z => (z-p)*moved F A z) (𝓝[≠] p) (𝓝 (r/p)) := by
  have ht : Tendsto (fun z : ℂ => z) (𝓝[≠] p) (𝓝 p) := nhdsWithin_le_nhds
  have hz : Tendsto (fun z => (z-p)*A z) (𝓝[≠] p) (𝓝 0) := by
    simpa using (ht.sub_const p).mul (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h := (hr.add hz).div ht hp
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro z
  simp only [Pi.div_apply,Pi.add_apply,moved]
  ring

#print axioms moved_mer
#print axioms moved_regular
#print axioms moved_residue

theorem kernel_int {C : ℝ} (hf : Continuous f)
    (he : ∀ x, 0 ≤ x → |f x| ≤ C * exp (α*x)) {z : ℂ} (hz : α < z.re) :
    IntegrableOn (kernel f z) (Ici 0) := by
  have hg : IntegrableOn (fun x => C * exp ((α-z.re)*x)) (Ici (0:ℝ)) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr
      (integrableOn_exp_mul_Ioi (sub_neg.mpr hz) 0)).const_mul _
  refine hg.mono' (Continuous.aestronglyMeasurable (by unfold kernel; fun_prop)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0:ℝ)))] with x hx
  simp only [kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
    Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [sub_mul,Real.exp_sub,div_eq_mul_inv,← Real.exp_neg,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he x hx) (exp_pos _).le

theorem cell_control (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C) (v : ℝ → ℝ)
    (hd : ∀ x, 0 ≤ x → HasDerivAt f (v x) x)
    (he : ∀ x, 0 ≤ x → |f x| + |v x| ≤ C * exp (α*x)) :
    CellControl s α f := by
  intro z hz
  obtain ⟨a,ha,ha'⟩ := exists_between hz
  let R := ‖z‖ + 1
  let K := max (α-a) 0
  have hR : 0 < R := by unfold R; positivity
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨{w : ℂ | a < w.re} ∩ {w : ℂ | ‖w‖ < R},
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const),⟨ha',by change ‖z‖ < ‖z‖ + 1; linarith⟩,
    a,C*(1+R)*exp (K*s),ha,by positivity,?_⟩
  intro w hw
  have hw1 : a ≤ w.re := le_of_lt hw.1
  have hw2 : ‖w‖ ≤ R := le_of_lt hw.2
  refine ⟨hw1,?_⟩
  intro n x hx
  let t := time s n
  let g := fun y : ℝ => ((v y:ℂ) - w*(f y:ℂ)) * Complex.exp (-(w*y))
  have ht : 0 ≤ t := time_nonneg hs n
  have dig : ∀ y ∈ Icc t x, HasDerivWithinAt (kernel f w) (g y) (Icc t x) y := by
    intro y hy
    have hy' := hd y (ht.trans hy.1)
    have h := hy'.ofReal_comp.mul (((hasDerivAt_id' y).ofReal_comp.const_mul w).neg.cexp)
    have hg : HasDerivAt (kernel f w) (g y) y := by
      convert! h using 1 <;> first | rfl | (unfold g; simp; ring)
    exact hg.hasDerivWithinAt
  rw [norm_sub_rev]
  refine norm_image_sub_le_of_norm_deriv_le_segment' dig ?_ x ⟨hx.1,le_rfl⟩
  intro y hy
  have h0 := ht.trans hy.1
  have h1 : |f y| ≤ C * exp (α*y) := by linarith [he y h0, abs_nonneg (v y)]
  have h2 : |v y| ≤ C * exp (α*y) := by linarith [he y h0, abs_nonneg (f y)]
  have h3 : ‖(v y:ℂ) - w*(f y:ℂ)‖ ≤ C*(1+R)*exp (α*y) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    refine (add_le_add h2 (mul_le_mul hw2 h1 (abs_nonneg _) hR.le)).trans ?_
    exact le_of_eq (by ring)
  have h4 : y-t ≤ s := by
    have h5 := (inc_bounds hs n).2.trans (div_le_self hs.le (by simp))
    exact (sub_le_sub (hy.2.trans hx.2).le le_rfl).trans h5
  have h5 : α*y + -(w.re*y) ≤ K*s + (α-w.re)*t := by
    have hk : α-w.re ≤ K := (sub_le_sub le_rfl hw1).trans (le_max_left _ _)
    linarith [mul_le_mul hk h4 (sub_nonneg.mpr hy.1) hK]
  unfold g
  rw [norm_mul,Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  refine (mul_le_mul_of_nonneg_right h3 (exp_pos _).le).trans ?_
  rw [mul_assoc (C*(1+R)),← exp_add,mul_assoc (C*(1+R)),← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h5) (by positivity)

#print axioms kernel_int
#print axioms cell_control

/-- Power grid criterion. G is the continuation of the original transform,
before adding the cell errors and dividing by z. -/
theorem continued_grid {α C b B : ℝ} (hs : 0 < s) (hb : 0 < b) (hB : 0 ≤ B)
    (hsb : α-1/s ≤ b) (hC : 0 ≤ C)
    (f v : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (v t) t)
    (hen : ∀ t, 0 ≤ t → |f t| + |v t| ≤ C * exp (α*t))
    (S : ℕ → ℝ) (E : ℝ) (he : 0 ≤ E)
    (hc : ∀ n, pref (jumps s f) n ≤ S (n+1) + E)
    (hU : ∀ k : ℕ, (∑ m ∈ Finset.Ico (2^k) (2*2^k), max (S m) 0) / ((2:ℝ)^k)
      ≤ B * exp (b*(s*log ((2:ℝ)^k))))
    (G : ℂ → ℂ) (hm : MeromorphicOn G {z | b < z.re})
    (hg : ∀ z : ℂ, max α 0 < z.re → G z = laplace f z)
    (hp : ∀ a : ℝ, b < a → meromorphicOrderAt G (a:ℂ) < 0 →
      ∃ r : ℝ, 0 < r ∧ Tendsto (fun z : ℂ => (z-a)*G z) (𝓝[≠] (a:ℂ)) (𝓝 (r:ℂ))) :
    ∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt G z := by
  have hF : ∀ x, 0 ≤ x → |f x| ≤ C * exp (α*x) :=
    fun x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (hen x hx)
  have ha : AnalyticOnNhd ℂ (correction s f) {z | b < z.re} :=
    fun z hz => correction_analytic hs hf (cell_control hs hC v hd hen) z (hsb.trans_lt hz)
  have hn (z : ℂ) (hz : b < z.re) : z ≠ 0 := by
    intro h
    have := hb.trans hz
    simp [h] at this
  let F := moved G (correction s f)
  have hm' : MeromorphicOn F {z | b < z.re} := fun z hz => moved_mer (hm z hz) (ha z hz)
  have hg' (z : ℂ) (hz : max α 0 < z.re) :
      z*F z = laplace f z + ∑' n, err s f z n := by
    have h0 : z ≠ 0 := by
      intro h
      have := (max_lt_iff.mp hz).2
      simp [h] at this
    unfold F moved correction
    rw [mul_div_cancel₀ _ h0,hg z hz]
  have hp' (a : ℝ) (h : b < a) (ho : meromorphicOrderAt F (a:ℂ) < 0) :
      ∃ r : ℝ, 0 < r ∧ Tendsto (fun z : ℂ => (z-a)*F z) (𝓝[≠] (a:ℂ)) (𝓝 (r:ℂ)) := by
    have ho' : meromorphicOrderAt G (a:ℂ) < 0 :=
      lt_of_not_ge (fun he => ho.not_ge ((moved_regular (hm _ h) (ha _ h) (hn _ h)).mpr he))
    obtain ⟨r,hr,ht⟩ := hp a h ho'
    refine ⟨r/a,div_pos hr (hb.trans h),?_⟩
    rw [Complex.ofReal_div]
    exact moved_residue (hn _ h) (ha _ h) ht
  have h0 := finite_transfer hs hb.le hB f hF S E he hc hU
    (fun _ hz => kernel_int hf hF (max_lt_iff.mp hz).1) F hm' hg' hp'
  exact fun z hz => (moved_regular (hm z hz) (ha z hz) (hn z hz)).mp (h0 z hz)

#print axioms continued_grid

end OrbContinuous.Sign
end
