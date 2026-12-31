import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

namespace PrimeOrb.Frequencies31
open MeasureTheory Set Filter Topology Complex
noncomputable section

def wave (r t : ℝ) := exp (I * (r:ℂ) * t)
@[simp] theorem modulus (r t : ℝ) : ‖wave r t‖ = 1 := by
  simp [wave,norm_exp]

def J := Ioc (0:ℝ) 1

theorem unit (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x : E) :
    (∫ _ in J, x) = x := by
  simp [J]

theorem kernel (r : ℝ) :
    Tendsto (fun T : ℝ => ∫ x in J, wave r (T*x)) atTop (𝓝 (if r=0 then 1 else 0)) := by
  by_cases h : r=0
  · subst r
    simp [wave,J]
  rw [ite_eq_right h]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun T : ℝ => 2/(|r| * T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (abs_pos.mpr h))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  let c := I * (r:ℂ) * T
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr h))
    (ofReal_ne_zero.mpr hT.ne')
  have eq : (fun x : ℝ => wave r (T*x)) = fun x : ℝ => exp (c*x) := by
    funext x
    simp [wave,c,mul_assoc]
  rw [eq,J,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_exp_mul_complex hc,ofReal_one,ofReal_zero,mul_one,mul_zero,exp_zero,norm_div]
  have hn : ‖c‖ = |r| * T := by simp [c,Real.norm_eq_abs,abs_of_pos hT]
  rw [hn]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (by change ‖wave r T‖ + ‖(1:ℂ)‖ ≤ 2; simp; norm_num)) (by positivity)

variable {ι : Type*} [Countable ι] {a : ι → ℂ} {γ : ι → ℝ} {U : ℝ → ℝ}

def mean (U : ℝ → ℝ) (r T : ℝ) :=
  ∫ x in J, (U (T*x):ℂ) * wave (-r) (T*x)

def coeff (a : ι → ℂ) (γ : ι → ℝ) (r : ℝ) :=
  ∑' i, if γ i = r then a i else 0

theorem extract (ha : Summable fun i => ‖a i‖)
    (hu : ∀ t, (U t : ℂ) = ∑' i, a i * wave (γ i) t) (r : ℝ) :
    Tendsto (mean U r) atTop (𝓝 (coeff a γ r)) := by
  let F (T : ℝ) (i : ι) (x : ℝ) := a i * wave (γ i-r) (T*x)
  have hi (T : ℝ) (i : ι) : IntegrableOn (F T i) J :=
    (show Continuous (F T i) by unfold F wave; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn (T : ℝ) (i : ι) : (∫ x in J, ‖F T i x‖) = ‖a i‖ := by
    simp [F,J]
  have eq (T : ℝ) : mean U r T = ∑' i, ∫ x in J, F T i x := by
    rw [integral_tsum_of_summable_integral_norm (hi T) (by simp_rw [hn]; exact ha)]
    unfold mean
    congr 1
    funext x
    rw [hu,← tsum_mul_right]
    refine tsum_congr fun i => ?_
    unfold F wave
    rw [mul_assoc,← exp_add]
    push_cast
    ring_nf
  simp_rw [funext eq]
  refine tendsto_tsum_of_dominated_convergence ha ?_ (Eventually.of_forall fun T i =>
    (norm_integral_le_integral_norm _).trans_eq (hn T i))
  intro i
  simp only [F,integral_const_mul]
  have h := (kernel (γ i-r)).const_mul (a i)
  by_cases he : γ i = r <;> simpa [sub_eq_zero,he] using h


theorem classical_mean (U : ℝ → ℝ) (r T : ℝ) (hT : 0 < T) :
    mean U r T = T⁻¹ • ∫ x in (0:ℝ)..T, (U x:ℂ) * wave (-r) x := by
  unfold mean J
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simpa only [mul_zero,mul_one] using intervalIntegral.integral_comp_mul_left
    (fun x => (U x:ℂ) * wave (-r) x) (a:=0) (b:=1) hT.ne'

omit [Countable ι] in
theorem posMean (ha : Summable fun i => ‖a i‖)
    (hu : ∀ t, (U t : ℂ) = ∑' i, a i * wave (γ i) t)
    (hp : Tendsto (fun t => max (U t) 0) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ∫ x in J, max (U (T*x)) 0) atTop (𝓝 0) := by
  have hc : Continuous U := by
    have he : Continuous (fun t => ∑' i, a i * wave (γ i) t) :=
      continuous_tsum (fun i => by unfold wave; fun_prop) ha (fun i t => by simp)
    simp_rw [← hu] at he
    exact Complex.continuous_re.comp he
  have hh : Tendsto (fun T : ℝ => ∫ x in J, max (U (T*x)) 0) atTop
      (𝓝 (∫ _ in J, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∑' i, ‖a i‖)
      (.of_forall fun T => (show Continuous (fun x => max (U (T*x)) 0) by fun_prop).aestronglyMeasurable)
      (.of_forall fun T => .of_forall fun x => ?_) ?_ ?_
    · rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (tsum_nonneg fun i => norm_nonneg _)
      have hs : Summable fun i => ‖a i * wave (γ i) (T*x)‖ := by simpa using ha
      have hh := norm_tsum_le_tsum_norm hs
      rw [← hu,norm_real,Real.norm_eq_abs] at hh
      exact (le_abs_self _).trans (by simpa using hh)
    · exact (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioc)] with x hx
      exact hp.comp (tendsto_id.atTop_mul_const hx.1)
  simpa using hh

theorem meanBound (r T : ℝ) :
    ‖mean U r T‖ ≤ ∫ x in J, |U (T*x)| := by
  unfold mean
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [Real.norm_eq_abs]

theorem absoluteMean (ha : Summable fun i => ‖a i‖)
    (hu : ∀ t, (U t : ℂ) = ∑' i, a i * wave (γ i) t)
    (hp : Tendsto (fun t => max (U t) 0) atTop (𝓝 0))
    (hz : 0 ≤ (coeff a γ 0).re) :
    Tendsto (fun T : ℝ => ∫ x in J, |U (T*x)|) atTop (𝓝 0) := by
  have hc : Continuous U := by
    have he : Continuous (fun t => ∑' i, a i * wave (γ i) t) :=
      continuous_tsum (fun i => by unfold wave; fun_prop) ha (fun i t => by simp)
    simp_rw [← hu] at he
    exact Complex.continuous_re.comp he
  have hm := ((posMean ha hu hp).const_mul 2).sub
    (Complex.continuous_re.continuousAt.tendsto.comp (extract ha hu 0))
  have hv : Tendsto (fun T : ℝ => ∫ x in J, |U (T*x)|) atTop
      (𝓝 (2*0-(coeff a γ 0).re)) := by
    refine hm.congr' (Eventually.of_forall fun T => ?_)
    have hi : IntegrableOn (fun x => U (T*x)) J :=
      (show Continuous (fun x => U (T*x)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hj : IntegrableOn (fun x => max (U (T*x)) 0) J := Integrable.pos_part hi
    have he : (mean U 0 T).re = ∫ x in J, U (T*x) := by
      simp [mean,wave,integral_complex_ofReal]
    change 2 * (∫ x in J, max (U (T*x)) 0) - (mean U 0 T).re = _
    rw [he,← integral_const_mul,← integral_sub (hj.const_mul _) hi]
    congr 1
    funext x
    rcases le_total (U (T*x)) 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h]; ring
    · rw [max_eq_left h,abs_of_nonneg h]; ring
  have hl := le_of_tendsto_of_tendsto tendsto_const_nhds hv
    (.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _))
  rwa [show 2*0-(coeff a γ 0).re=0 by linarith] at hv

theorem grouped_zero (ha : Summable fun i => ‖a i‖)
    (hu : ∀ t, (U t : ℂ) = ∑' i, a i * wave (γ i) t)
    (hp : Tendsto (fun t => max (U t) 0) atTop (𝓝 0))
    (hz : 0 ≤ (coeff a γ 0).re) (r : ℝ) : coeff a γ r = 0 := by
  refine tendsto_nhds_unique (extract ha hu r) (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  exact squeeze_zero (fun T => norm_nonneg _) (meanBound (U:=U) r) (absoluteMean ha hu hp hz)

omit [Countable ι] in
theorem isolate (a : ι → ℂ) (hγ : Function.Injective γ) (i : ι) :
    coeff a γ (γ i) = a i := by
  unfold coeff
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    exact ite_eq_right (fun h => hj (hγ h))

theorem vanish (ha : Summable fun i => ‖a i‖) (hγ : Function.Injective γ)
    (hu : ∀ t, (U t : ℂ) = ∑' i, a i * wave (γ i) t)
    (hp : Tendsto (fun t => max (U t) 0) atTop (𝓝 0))
    (hz : ∀ i, γ i = 0 → 0 ≤ (a i).re) (i : ι) : a i = 0 := by
  have hc : 0 ≤ (coeff a γ 0).re := by
    by_cases h : ∃ j, γ j = 0
    · obtain ⟨j,hj⟩ := h
      rw [show coeff a γ 0 = a j by rw [← hj,isolate a hγ]]
      exact hz j hj
    · have h : ∀ j, γ j ≠ 0 := fun j hj => h ⟨j,hj⟩
      simp [coeff,h]
  exact (isolate a hγ i).symm.trans (grouped_zero ha hu hp hc _)
#print axioms unit
#print axioms kernel
#print axioms extract
#print axioms classical_mean
#print axioms posMean
#print axioms meanBound
#print axioms absoluteMean
#print axioms grouped_zero
#print axioms isolate
#print axioms vanish
end
end PrimeOrb.Frequencies31
