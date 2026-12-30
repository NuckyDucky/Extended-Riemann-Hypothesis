import Mathlib

/-!
# The disk criterion

Only the germ of the input G at zero enters the test. At each positive
radius below one, the absolute Taylor sums must have bounded prefixes
arbitrarily far out. The final theorem proves equivalence with Mathlib's
Riemann hypothesis for the germ formed from the von Mangoldt series.
-/
noncomputable section
open Filter Finset Topology Metric
namespace GrandRH.Disk

def coeff (G : ℂ → ℂ) (k : ℕ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k G 0

def Bounded (a : ℕ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∃ᶠ N : ℕ in atTop,
     ∑ k ∈ range N, ‖a k‖ * r^k ≤ C

theorem bounded_iff (a : ℕ → ℂ) :
    Bounded a ↔ ∀ r : ℝ, 0 < r → r < 1 → Summable (fun k => ‖a k‖ * r^k) := by
  constructor
  · intro h r hr h1
    obtain ⟨C, hc⟩ := h r hr h1
    refine summable_of_sum_range_le (c := C) (fun k => by positivity) fun N => ?_
    obtain ⟨M, hM, hn⟩ := (hc.and_eventually (eventually_ge_atTop N)).exists
    exact (sum_le_sum_of_subset_of_nonneg (range_mono hn) (by intros; positivity)).trans hM
  · intro h r hr h1
    exact ⟨_, (Eventually.of_forall fun N => (h r hr h1).sum_le_tsum
      (range N) fun k _ => by positivity).frequently⟩

def series (a : ℕ → ℂ) (z : ℂ) := ∑' k, a k * z^k

theorem series_holo {a : ℕ → ℂ} (h : Bounded a) :
    AnalyticOnNhd ℂ (series a) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have hs := (bounded_iff a).mp h r ((norm_nonneg _).trans_lt hzr) hr
  have hd : DifferentiableOn ℂ (series a) (ball (0 : ℂ) r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun k w => a k * w^k) hs (fun k => by fun_prop) isOpen_ball ?_
    intro k w hw
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw).le k) (norm_nonneg _)
  exact hd.analyticOnNhd isOpen_ball _ (mem_ball_zero_iff.mpr hzr)

theorem taylor {F : ℂ → ℂ} {r : ℝ}
    (h : DifferentiableOn ℂ F (ball (0 : ℂ) r)) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun k => coeff F k * z^k) (F z) := by
  refine (Complex.hasSum_taylorSeries_on_ball h
    (mem_ball_zero_iff.mpr hz)).congr_fun fun k => ?_
  simp only [coeff, sub_zero, smul_eq_mul]
  ring

theorem agree {F : ℂ → ℂ} (h : AnalyticAt ℂ F 0) :
    series (coeff F) =ᶠ[𝓝 0] F := by
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  have hd : DifferentiableOn ℂ F (ball (0 : ℂ) r) :=
    fun z hz => (show AnalyticAt ℂ F z from hh hz).differentiableAt.differentiableWithinAt
  exact eventually_of_mem (ball_mem_nhds _ hr) fun z hz =>
    (taylor hd (mem_ball_zero_iff.mp hz)).tsum_eq

theorem radius {F : ℂ → ℂ} (h : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) :
    Bounded (coeff F) := by
  rw [bounded_iff]
  intro r hr hr1
  have ht := (taylor h.differentiableOn (z := (r : ℂ)) (by simpa [abs_of_pos hr])).summable
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    using ht.norm

/-- A zero gives a simple pole in the logarithmic derivative, even for a multiple zero. -/
theorem log_test {f G : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hu : f 0 ≠ 0) (hg : G =ᶠ[𝓝 0] logDeriv f) :
    Bounded (coeff G) ↔ ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 := by
  have ec : coeff G = coeff (logDeriv f) := by
    funext k
    exact congrArg ((k.factorial : ℂ)⁻¹ * ·) (hg.iteratedDeriv_eq k)
  rw [ec]
  have h0 := mem_ball_self (x := (0 : ℂ)) zero_lt_one
  constructor
  · intro h z hz he
    have hconn := (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected
    have hm := hf.meromorphicOn
    have htop : meromorphicOrderAt f 0 ≠ ⊤ := by
      rw [(tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hm 0 h0)).mp
        ⟨_, hu, (hf 0 h0).continuousAt.continuousWithinAt⟩]
      simp
    have hfin := hm.meromorphicOrderAt_ne_top_of_isPreconnected hconn h0 hz htop
    have hzero : meromorphicOrderAt f z ≠ 0 := by
      intro e
      obtain ⟨c, hc, ht⟩ := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hm z hz)).mpr e
      exact hc ((tendsto_nhds_unique ht (hf z hz).continuousAt.continuousWithinAt).trans he)
    have hh := series_holo h
    have ha : AnalyticAt ℂ (logDeriv f) 0 := (hf 0 h0).deriv.div (hf 0 h0) hu
    have localEq : meromorphicOrderAt (logDeriv f - series (coeff (logDeriv f))) 0 = ⊤ := by
      apply meromorphicOrderAt_eq_top_iff.mpr
      exact ((agree ha).symm.filter_mono nhdsWithin_le_nhds).mono
        fun _ h' => sub_eq_zero.mpr h'
    have extEq := (hm.logDeriv.sub hh.meromorphicOn).meromorphicOrderAt_eq_top_of_isPreconnected
      hconn h0 hz localEq
    have heq : logDeriv f =ᶠ[𝓝[≠] z] series (coeff (logDeriv f)) :=
      (meromorphicOrderAt_eq_top_iff.mp extEq).mono fun _ e => sub_eq_zero.mp e
    have hn := (hh z hz).meromorphicOrderAt_nonneg
    rw [← meromorphicOrderAt_congr heq, meromorphicOrderAt_logDeriv_eq_neg_one hzero hfin] at hn
    exact (by decide : ¬ (0 : WithTop ℤ) ≤ -1) hn
  · intro h
    exact radius fun z hz => (hf z hz).deriv.div (hf z hz) (h z hz)

/-! ## The right half-plane -/

def φ (z : ℂ) : ℂ := (2 + z) / (1 - z)

@[simp] theorem φ_zero : φ 0 = 2 := by simp [φ]

theorem halfplane_iff (s : ℂ) : ‖s - 2‖ < ‖s + 1‖ ↔ 1 / 2 < s.re := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  norm_num
  constructor <;> intro h <;> linarith

theorem φ_den {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro e
  rw [mem_ball_zero_iff, ← sub_eq_zero.mp e, norm_one] at hz
  exact lt_irrefl _ hz

theorem φ_analytic : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := by
  intro z hz
  have num : AnalyticAt ℂ (fun w : ℂ ↦ 2 + w) z := by fun_prop
  have den : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) z := by fun_prop
  exact num.div den (φ_den hz)

theorem φ_right {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 / 2 < (φ z).re := by
  have e : φ z - 2 = z * (φ z + 1) := by
    unfold φ
    field_simp [φ_den hz]
    ring
  have ne : φ z + 1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at e
    rw [sub_eq_zero.mp e] at h
    norm_num at h
  rw [← halfplane_iff, e, norm_mul]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr ne) (mem_ball_zero_iff.mp hz)

theorem φ_onto {s : ℂ} (hs : 1 / 2 < s.re) :
    ∃ z ∈ ball (0 : ℂ) 1, φ z = s := by
  have ht := (halfplane_iff s).mpr hs
  have hp := (norm_nonneg _).trans_lt ht
  have hz : (s - 2) / (s + 1) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_div, div_lt_one hp]
  refine ⟨_, hz, ?_⟩
  rw [φ, div_eq_iff (φ_den hz)]
  field_simp [norm_pos_iff.mp hp]
  ring

/-- Transfer a local logarithmic derivative identity to a zero-free half-plane. -/
theorem halfplane_test {f G : ℂ → ℂ}
    (hf : ∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ f s) (hu : f 2 ≠ 0)
    (hg : G =ᶠ[𝓝 0] fun z ↦ logDeriv f (φ z) * deriv φ z) :
    Bounded (coeff G) ↔ ∀ s : ℂ, 1 / 2 < s.re → f s ≠ 0 := by
  have hd : AnalyticOnNhd ℂ (f ∘ φ) (ball (0 : ℂ) 1) :=
    fun z hz ↦ (hf _ (φ_right hz)).comp (φ_analytic z hz)
  have he : G =ᶠ[𝓝 0] logDeriv (f ∘ φ) := by
    filter_upwards [hg, ball_mem_nhds (0 : ℂ) zero_lt_one] with z he hz
    exact he.trans (logDeriv_comp (hf _ (φ_right hz)).differentiableAt
      (φ_analytic z hz).differentiableAt).symm
  rw [log_test hd (by simpa using hu) he]
  constructor
  · intro H s hs
    obtain ⟨z, hz, rfl⟩ := φ_onto hs
    exact H z hz
  · exact fun H z hz ↦ H _ (φ_right hz)

/-- The analytic function f may include a pole correction. The function F whose
zeros are tested may also include archimedean factors. Only the right half of
the open strip needs a comparison, provided F has the indicated reflection. -/
theorem strip_test {f F G : ℂ → ℂ}
    (hf : ∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ f s)
    (hu : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0)
    (hg : G =ᶠ[𝓝 0] fun z ↦ logDeriv f (φ z) * deriv φ z)
    (he : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → (f s = 0 ↔ F s = 0))
    (hr : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → F s = 0 →
      ∃ t : ℂ, 1 / 2 < t.re ∧ t.re < 1 ∧ F t = 0) :
    (∀ s : ℂ, 0 < s.re → s.re < 1 → F s = 0 → s.re = 1 / 2) ↔
      Bounded (coeff G) := by
  rw [halfplane_test hf (hu 2 (by norm_num)) hg]
  constructor
  · intro H s hs
    rcases lt_or_ge s.re 1 with h | h
    · exact fun z ↦ hs.ne' (H s (by linarith) h ((he s hs h).mp z))
    · exact hu s h
  · intro H s a b z
    rcases lt_trichotomy s.re (1 / 2) with lt | eq | gt
    · obtain ⟨t, ht, ht', zt⟩ := hr s a lt z
      exact (H t ht ((he t ht ht').mpr zt)).elim
    · exact eq
    · exact (H s gt ((he s gt b).mpr z)).elim

/-! ## Zeta, including its pole at one -/

def regularZeta : ℂ → ℂ :=
  Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1

theorem regularZeta_germ {s : ℂ} (hs : s ≠ 1) :
    regularZeta =ᶠ[𝓝 s] fun t ↦ (t - 1) * riemannZeta t :=
  (eventually_ne_nhds hs).mono fun _ h ↦ Function.update_of_ne h ..

theorem regularZeta_analytic (s : ℂ) : AnalyticAt ℂ regularZeta s := by
  have away : ∀ t : ℂ, t ≠ 1 → AnalyticAt ℂ regularZeta t := by
    intro t ht
    have a : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) t := by fun_prop
    exact (a.mul (analyticOn_riemannZeta t ht)).congr (regularZeta_germ ht).symm
  rcases eq_or_ne s 1 with rfl | h
  · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.mpr riemannZeta_residue_one)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (away t ht).differentiableAt
  · exact away s h

theorem regularZeta_nonzero (s : ℂ) (hs : 1 ≤ s.re) : regularZeta s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h
  · simp [regularZeta]
  rw [(regularZeta_germ h).eq_of_nhds]
  exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hs)

/-- The pole correction and the von Mangoldt series, pulled back to the disk.
Only values near zero, where the series converges absolutely, enter the test. -/
def primeGerm (z : ℂ) : ℂ :=
  ((φ z - 1)⁻¹ - LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (φ z)) * deriv φ z

theorem primeGerm_eq :
    primeGerm =ᶠ[𝓝 0] fun z ↦ logDeriv regularZeta (φ z) * deriv φ z := by
  have hφ : ContinuousAt (fun z ↦ (φ z).re) 0 :=
    (φ_analytic 0 (mem_ball_self zero_lt_one)).continuousAt.re
  filter_upwards [hφ (Ioi_mem_nhds (by norm_num : (1 : ℝ) < (φ 0).re))] with z h
  change 1 < (φ z).re at h
  have ne : φ z ≠ 1 := by
    intro e
    simp [e] at h
  have lin : HasDerivAt (fun s : ℂ ↦ s - 1) 1 (φ z) := (hasDerivAt_id' _).sub_const 1
  rw [primeGerm, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h,
    (logDeriv_congr_nhds (regularZeta_germ ne)).eq_of_nhds,
    logDeriv_fun_mul (f := fun s : ℂ ↦ s - 1) (g := riemannZeta) (φ z)
      (sub_ne_zero.mpr ne) (riemannZeta_ne_zero_of_one_le_re h.le)
      lin.differentiableAt (differentiableAt_riemannZeta ne),
    logDeriv_apply, lin.deriv, logDeriv_apply, one_div, neg_div, sub_neg_eq_add]

theorem zeta_reflect (s : ℂ) (a : 0 < s.re) (b : s.re < 1 / 2)
    (z : riemannZeta s = 0) : ∃ t : ℂ, 1 / 2 < t.re ∧ t.re < 1 ∧ riemannZeta t = 0 := by
  have hn : ∀ n : ℕ, s ≠ -n := by
    rintro n rfl
    simp at a
    exact (Nat.cast_nonneg (α := ℝ) n).not_gt a
  have ne : s ≠ 1 := by rintro rfl; norm_num at b
  refine ⟨1 - s, by simp; linarith, by simp; linarith, ?_⟩
  rw [riemannZeta_one_sub hn ne, z, mul_zero]

/-- An equivalence with the standard Riemann hypothesis, with no analytic inputs
left as hypotheses. Neither direction asserts that the boundedness test holds. -/
theorem riemann_iff : RiemannHypothesis ↔ Bounded (coeff primeGerm) := by
  have eq : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 →
      (regularZeta s = 0 ↔ riemannZeta s = 0) := by
    intro s _ b
    have hs : s ≠ 1 := by rintro rfl; simp at b
    rw [(regularZeta_germ hs).eq_of_nhds, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hs)]
  rw [← strip_test (fun s _ ↦ regularZeta_analytic s) regularZeta_nonzero
    primeGerm_eq eq zeta_reflect]
  constructor
  · intro H s a b z
    apply H s z
    · rintro ⟨n, rfl⟩
      norm_num at a
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · rintro rfl
      simp at b
  · intro H s z nt _
    exact H s (lt_of_not_ge fun hs ↦ nt ((riemannZeta_eq_zero_iff_of_re_nonpos hs).mp z))
      (lt_of_not_ge fun hs ↦ riemannZeta_ne_zero_of_one_le_re hs z) z

#print axioms bounded_iff
#print axioms series_holo
#print axioms log_test
#print axioms φ_onto
#print axioms halfplane_test
#print axioms strip_test
#print axioms regularZeta_analytic
#print axioms primeGerm_eq
#print axioms riemann_iff
end GrandRH.Disk
