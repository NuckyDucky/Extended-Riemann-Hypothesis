import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace OrbContinuous.Sign
open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped Topology ENNReal
set_option maxHeartbeats 900000

def ray : Measure ℝ := volume.restrict (Ici 0)
def X (t : ℝ) := -t
def part (V : ℝ → ℝ) (t : ℝ) := max (V t) 0
def mass (V : ℝ → ℝ) := ray.withDensity (fun t => ENNReal.ofReal (part V t))
def L (V : ℝ → ℝ) (z : ℂ) := ∫ t, (V t : ℂ)*Complex.exp (z*(X t : ℂ)) ∂ray
def W (V : ℝ → ℝ) (σ t : ℝ) := V t * Real.exp (σ * X t)
def Right (V : ℝ → ℝ) (b : ℝ) := ∀ σ : ℝ, b < σ → Integrable (W V σ) ray

variable {V : ℝ → ℝ} {a b c : ℝ} {z : ℂ}

theorem growth (hv : LocallyIntegrableOn V (Ici 0))
    (he : V =O[atTop] (fun t : ℝ => Real.exp (a*t))) : Right V a := by
  intro σ hσ
  have hl : LocallyIntegrableOn (W V σ) (Ici 0) :=
    hv.mul_continuousOn (g := fun t => Real.exp (σ * -t)) (by fun_prop) isClosed_Ici.isLocallyClosed
  refine hl.integrableOn_of_isBigO_atTop (g := fun t => Real.exp ((a-σ)*t)) ?_
    ⟨Ioi 0,Ioi_mem_atTop _,integrableOn_exp_mul_Ioi (sub_neg.mpr hσ) 0⟩
  obtain ⟨C,hC⟩ := isBigO_iff.mp he
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [hC] with t ht
  rw [W,X,norm_mul,show (a-σ)*t = a*t+σ*(-t) by ring,Real.exp_add,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

lemma meas (hv : AEMeasurable V ray) :
    AEMeasurable (fun t => ENNReal.ofReal (part V t)) ray :=
  (hv.max aemeasurable_const).ennreal_ofReal

lemma part_eq (t : ℝ) : (ENNReal.ofReal (part V t)).toReal = part V t :=
  ENNReal.toReal_ofReal (le_max_right _ _)

theorem exp_iff (hv : AEMeasurable V ray) (σ : ℝ) :
    σ ∈ integrableExpSet X (mass V) ↔ Integrable (W (part V) σ) ray := by
  unfold integrableExpSet mass
  rw [mem_ofPred_eq,integrable_withDensity_iff_integrable_smul₀' (meas hv)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [part_eq,smul_eq_mul]
  rfl

theorem x_nonpos (V : ℝ → ℝ) : ∀ᵐ t ∂mass V, X t ≤ 0 := by
  apply (withDensity_absolutelyContinuous ray (fun t => ENNReal.ofReal (part V t))).ae_le
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ici (0:ℝ)) measurableSet_Ici] with t ht
  exact neg_nonpos.mpr ht

theorem negative_right (hp : Right (part V) b) (hc : Right V c) (hb : b ≤ c) :
    Right (part (-V)) c := by
  intro σ hσ
  refine ((hp σ (hb.trans_lt hσ)).sub (hc σ hσ)).congr (Eventually.of_forall ?_)
  intro t
  change part V t * _ - V t * _ = part (-V) t * _
  rw [← sub_mul]
  congr 1
  unfold part
  simp only [Pi.neg_apply]
  rcases le_total (V t) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub]
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_self]

theorem inside (hv : AEMeasurable V ray) (hp : Right (part V) b) (hz : b < z.re) :
    z.re ∈ interior (integrableExpSet X (mass V)) :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Ioi_mem_nhds hz)
    (fun ⦃t⦄ ht => (exp_iff hv t).mpr (hp t ht)))

theorem part_int (hv : AEMeasurable V ray) (hp : Right (part V) b) (hz : b < z.re) :
    Integrable (fun t => (part V t : ℂ)*Complex.exp (z*(X t : ℂ))) ray := by
  have hi : Integrable (fun t => Complex.exp (z*(X t : ℂ))) (mass V) := by
    simpa using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet (inside hv hp hz) 0
  unfold mass at hi
  rw [integrable_withDensity_iff_integrable_smul₀' (meas hv)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hi
  simpa only [part_eq,Complex.real_smul] using hi

theorem part_laplace (hv : AEMeasurable V ray) (z : ℂ) :
    complexMGF X (mass V) z = L (part V) z := by
  unfold complexMGF mass
  rw [integral_withDensity_eq_integral_toReal_smul₀ (meas hv)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [part_eq,Complex.real_smul,L]

theorem split_laplace (hv : AEMeasurable V ray) (hp : Right (part V) b)
    (hn : Right (part (-V)) b) (hz : b < z.re) :
    L V z = (complexMGF X (mass V) - complexMGF X (mass (-V))) z := by
  rw [Pi.sub_apply,part_laplace hv,part_laplace hv.neg]
  unfold L
  rw [← integral_sub (part_int hv hp hz) (part_int hv.neg hn hz)]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro t
  dsimp only
  rw [← sub_mul,← Complex.ofReal_sub]
  have h : V t = part V t - part (-V) t := by
    unfold part
    simp only [Pi.neg_apply]
    rcases le_total (V t) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  exact congrArg (fun u : ℝ => (u:ℂ)*Complex.exp (z*(X t : ℂ))) h

#print axioms growth
#print axioms exp_iff
#print axioms x_nonpos
#print axioms negative_right
#print axioms inside
#print axioms part_int
#print axioms part_laplace
#print axioms split_laplace

/-- Specialization of PrimeOrb.Landau.signed to Ω = ℝ and X t = -t.
The argument order agrees with the shared supplier. -/
def SignedRule : Prop :=
  ∀ {μ : Measure ℝ} {A G : ℂ → ℂ} {b c : ℝ},
    (∀ᵐ t ∂μ, X t ≤ 0) →
    (∀ x : ℝ, c < x → x ∈ integrableExpSet X μ) → b < c →
    AnalyticOnNhd ℂ A {z | b < z.re} →
    MeromorphicOn G {z | b < z.re} →
    (∃ w : ℂ, c < w.re ∧ G =ᶠ[𝓝 w] (A - complexMGF X μ)) →
    (∀ a : ℝ, b < a → meromorphicOrderAt G (a:ℂ) < 0 →
      ∃ r : ℝ, 0 < r ∧ Tendsto (fun x : ℝ => (x-a)*(G x).re) (𝓝[>] a) (𝓝 r)) →
    (∀ x : ℝ, b < x → x ∈ integrableExpSet X μ) ∧
      ∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt G z

/-- Lemma 54.1. The conclusion concerns the defining integral itself,
including the values at removable singularities of the continuation. -/
theorem sign (landau : SignedRule) {G : ℂ → ℂ}
    (hv : LocallyIntegrableOn V (Ici 0))
    (he : V =O[atTop] (fun t : ℝ => Real.exp (a*t)))
    (hp : Right (part V) b)
    (hm : MeromorphicOn G {z | b < z.re})
    (hg : ∃ w : ℂ, max a b < w.re ∧ G =ᶠ[𝓝 w] L V)
    (hs : ∀ r : ℝ, b < r → meromorphicOrderAt G (r:ℂ) < 0 →
      ∃ u : ℝ, 0 < u ∧ Tendsto (fun x : ℝ => (x-r)*(G x).re) (𝓝[>] r) (𝓝 u)) :
    AnalyticOnNhd ℂ (L V) {z | b < z.re} ∧
      Right V b ∧ ∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt G z := by
  have hv' : AEMeasurable V ray := hv.aestronglyMeasurable.aemeasurable
  obtain ⟨w,hw,hg⟩ := hg
  obtain ⟨c,hc,hw'⟩ := exists_between hw
  have hb : b < c := (le_max_right _ _).trans_lt hc
  have hvr : Right V c := fun σ hσ => growth hv he σ
    (((le_max_left _ _).trans_lt hc).trans hσ)
  have hn := negative_right hp hvr hb.le
  have hp' : Right (part V) c := fun σ hσ => hp σ (hb.trans hσ)
  have ha : AnalyticOnNhd ℂ (complexMGF X (mass V)) {z | b < z.re} :=
    fun _ hz => analyticAt_complexMGF (inside hv' hp hz)
  have hg' : G =ᶠ[𝓝 w] (complexMGF X (mass V) - complexMGF X (mass (-V))) := by
    filter_upwards [hg,Complex.continuous_re.continuousAt.eventually
      (eventually_gt_nhds hw')] with z hgz hz
    exact hgz.trans (split_laplace hv' hp' hn hz)
  obtain ⟨hi,ho⟩ := landau (x_nonpos (-V))
    (fun σ hσ => (exp_iff hv'.neg σ).mpr (hn σ hσ)) hb ha hm ⟨w,hw',hg'⟩ hs
  have hn' : Right (part (-V)) b := fun σ hσ => (exp_iff hv'.neg σ).mp (hi σ hσ)
  refine ⟨?_,?_,ho⟩
  · intro z hz
    refine ((ha z hz).sub (analyticAt_complexMGF (inside hv'.neg hn' hz))).congr ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (eventually_gt_nhds (show b < z.re from hz))] with u hu
    exact (split_laplace hv' hp hn' hu).symm
  · intro σ hσ
    refine ((hp σ hσ).sub (hn' σ hσ)).congr (Eventually.of_forall ?_)
    intro t
    simp only [Pi.sub_apply,W,part,Pi.neg_apply]
    rcases le_total (V t) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      ring

#print axioms sign
end OrbContinuous.Sign
namespace OrbContinuous.Sign
open MeasureTheory Filter Set
open scoped Topology

/-- Cumulative step reading, with inclusive convention at each grid point.
The jumps may have either sign. -/
def cumulative (t u : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n, if t n ≤ x then u n else 0

def pulse (z : ℂ) (a v : ℝ) :=
  (Ici a).indicator (fun x : ℝ => (v:ℂ) * Complex.exp (-z * (x:ℂ)))

variable {a v : ℝ} {z : ℂ}

theorem pulse_integrable (ha : 0 ≤ a) (hz : 0 < z.re) (v : ℝ) :
    Integrable (pulse z a v) ray := by
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Ici
  unfold IntegrableOn ray
  rw [Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr ha)]
  apply Integrable.const_mul
  exact (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr
    (integrableOn_exp_mul_complex_Ioi (by simpa using hz) a)

theorem pulse_value (ha : 0 ≤ a) (hz : 0 < z.re) (v : ℝ) :
    z * (∫ x, pulse z a v x ∂ray) = (v:ℂ)*Complex.exp (-z*(a:ℂ)) := by
  have hz' : z ≠ 0 := by intro h; simp [h] at hz
  unfold pulse ray
  rw [integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr ha),
    integral_Ici_eq_integral_Ioi,integral_const_mul,
    integral_exp_mul_complex_Ioi (by simpa using hz),neg_div_neg_eq]
  field_simp

theorem pulse_norm (ha : 0 ≤ a) (hz : 0 < z.re) (v : ℝ) :
    (∫ x, ‖pulse z a v x‖ ∂ray) = |v| * Real.exp (-z.re*a) / z.re := by
  have eq : (fun x => ‖pulse z a v x‖) =
      (Ici a).indicator (fun x : ℝ => |v| * Real.exp (-z.re*x)) := by
    ext x
    by_cases h : x ∈ Ici a
    · simp [pulse,h,norm_mul,Complex.norm_exp,Complex.mul_re]
    · simp [pulse,h]
  change (∫ x, (fun x => ‖pulse z a v x‖) x ∂ray) = _
  rw [eq,ray,integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr ha),
    integral_Ici_eq_integral_Ioi,integral_const_mul,
    integral_exp_mul_Ioi (show -z.re < 0 by simpa using hz),neg_div_neg_eq,mul_div_assoc]

/-- The exact identity z ℒV = ∑ bₘ exp(−z tₘ). No smoothness or
spacing hypothesis is needed for this half of the sampling argument. -/
theorem step_transform (t u : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) (hz : 0 < z.re)
    (hu : Summable (fun n => |u n| * Real.exp (-z.re*t n))) :
    HasSum (fun n => (u n : ℂ) * Complex.exp (-z*(t n:ℂ))) (z * L (cumulative t u) z) := by
  have hi := hasSum_integral_of_summable_integral_norm
    (fun n => pulse_integrable (ht n) hz (u n))
    (by simp_rw [fun n => pulse_norm (ht n) hz (u n)]; exact hu.div_const _)
  have he : L (cumulative t u) z =
      ∫ x, ∑' n, pulse z (t n) (u n) x ∂ray := by
    refine integral_congr_ae (Eventually.of_forall ?_)
    intro x
    rw [cumulative,Complex.ofReal_tsum,← tsum_mul_right]
    apply tsum_congr
    intro n
    by_cases h : t n ≤ x <;> simp [pulse,mem_Ici,h,X,mul_neg,neg_mul]
  rw [he]
  simpa only [fun n => pulse_value (ht n) hz (u n)] using hi.mul_left z

#print axioms pulse_integrable
#print axioms pulse_value
#print axioms pulse_norm
#print axioms step_transform
end OrbContinuous.Sign
namespace OrbContinuous.Sign
open Real Filter Set

/-- Zero-based indexing starts the paper's positive integer m at n+1. -/
def time (s : ℝ) (n : ℕ) := s * log ((n:ℝ)+1)
def inc (s : ℝ) (n : ℕ) := time s (n+1) - time s n
def jumps (s : ℝ) (f : ℝ → ℝ) (n : ℕ) := inc s n * f (time s n)

theorem time_nonneg {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 ≤ time s n :=
  mul_nonneg hs.le (log_nonneg (by simp))

theorem inc_bounds {s : ℝ} (hs : 0 < s) (n : ℕ) :
    0 ≤ inc s n ∧ inc s n ≤ s / ((n:ℝ)+1) := by
  unfold inc time
  push_cast
  rw [← mul_sub, ← log_div (by positivity) (by positivity)]
  have h : ((n:ℝ)+1+1)/(n+1) = 1 + 1/((n:ℝ)+1) := by field_simp
  rw [h]
  constructor
  · exact mul_nonneg hs.le (log_nonneg (by have h : 0 < 1/((n:ℝ)+1) := by positivity; linarith))
  · have h' := log_le_sub_one_of_pos (show 0 < 1 + 1/((n:ℝ)+1) by positivity)
    rw [show s/((n:ℝ)+1) = s * (1/((n:ℝ)+1)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hs.le

theorem grid_transform {s α C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ t → |f t| ≤ C * exp (α*t)) {z : ℂ}
    (hz : 0 < z.re) (hz' : α < z.re) :
    HasSum (fun n => (jumps s f n : ℂ) * Complex.exp (-z*(time s n:ℂ)))
      (z * L (cumulative (time s) (jumps s f)) z) := by
  apply step_transform _ _ (time_nonneg hs) hz
  let p := 1 + s * (z.re - α)
  have hp : 1 < p := by unfold p; linarith [mul_pos hs (sub_pos.mpr hz')]
  have h : Summable (fun n : ℕ => (((n:ℝ)+1)^p)⁻¹) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (h.mul_left (s*C))
  intro n
  obtain ⟨hl,hu⟩ := inc_bounds hs n
  dsimp only [jumps]
  rw [abs_mul,abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hu (hf _ (time_nonneg hs n))
    (abs_nonneg _) (by positivity)) (exp_pos _).le).trans ?_
  have h1 : 0 < (n:ℝ)+1 := by positivity
  simp only [p,time,Real.rpow_def_of_pos h1]
  rw [show log ((n:ℝ)+1)*(1+s*(z.re-α)) =
      log ((n:ℝ)+1) - (α*(s*log ((n:ℝ)+1)) + -z.re*(s*log ((n:ℝ)+1))) by ring,
      Real.exp_sub,Real.exp_log h1,Real.exp_add]
  exact le_of_eq (by rw [inv_div]; ring)

#print axioms time_nonneg
#print axioms inc_bounds
#print axioms grid_transform
end OrbContinuous.Sign

