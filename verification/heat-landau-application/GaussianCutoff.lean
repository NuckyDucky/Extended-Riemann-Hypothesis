import GaussianShiftedSeries
import GaussianMultiplier
import CylinderSmoothingBound

namespace ERH.ExternalResearch
open Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

theorem rawGaussian_top_bound (B : ℝ) (hB : 0 < B) (b : ℕ → ℂ)
    (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) {t : ℝ} (ht : 1 ≤ t) :
    ‖rawGaussian b t‖ ≤ (3*B)*Real.exp (-t) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  refine (rawGaussian_bound B hB b hb ht0).trans ?_
  apply (div_le_iff₀ (sq_pos_of_pos ht0)).mpr
  have hsq : 1 ≤ t^2 := by nlinarith
  exact le_mul_of_one_le_right (by positivity) hsq

theorem rawGaussian_small_bound (B : ℝ) (hB : 0 < B) (b : ℕ → ℂ)
    (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) {t : ℝ} (ht : 0 < t) :
    ‖rawGaussian b t‖ ≤ (3*B)/t^2 := by
  refine (rawGaussian_bound B hB b hb ht).trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))

theorem rawGaussian_locallyIntegrable (B : ℝ) (hB : 0 < B)
    (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) :
    LocallyIntegrableOn (rawGaussian b) (Ioi 0) := by
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro K hK hc
  have hcont : ContinuousOn (fun t : ℝ => (3*B)/t^2) K :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun t ht => pow_ne_zero 2 (ne_of_gt (hK ht)))
  refine (hcont.integrableOn_compact hc).mono'
    (rawGaussian_measurable b).aestronglyMeasurable ?_
  apply (ae_restrict_iff' hc.measurableSet).mpr
  exact Eventually.of_forall fun t ht => rawGaussian_small_bound B hB b hb (hK ht)

theorem rawGaussian_mellin_convergent (B : ℝ) (hB : 0 < B)
    (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) {s : ℂ}
    (hs : 2 < s.re) : MellinConvergent (rawGaussian b) s := by
  have htop : Asymptotics.IsBigO atTop (rawGaussian b) (fun t : ℝ => Real.exp (-1*t)) := by
    apply Asymptotics.IsBigO.of_bound (3*B)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    simpa only [neg_one_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
      rawGaussian_top_bound B hB b hb ht
  have hbot : Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (rawGaussian b)
      (fun t : ℝ => t ^ (-(2:ℝ))) := by
    apply Asymptotics.IsBigO.of_bound (3*B)
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [Real.rpow_neg ht.le,Real.rpow_two,Real.norm_of_nonneg (by positivity),← div_eq_mul_inv]
    exact rawGaussian_small_bound B hB b hb ht
  exact mellinConvergent_of_isBigO_rpow_exp (by norm_num : (0:ℝ)<1)
    (rawGaussian_locallyIntegrable B hB b hb) htop hbot hs

def gaussianCutoff (b : ℕ → ℂ) : ℝ → ℂ := (Ici (1:ℝ)).indicator (rawGaussian b)

def gaussianCutoffCorrection (b : ℕ → ℂ) : ℂ → ℂ := mellin (gaussianCutoff b)

theorem gaussian_cutoff_entire (B : ℝ) (hB : 0 < B)
    (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) :
    Differentiable ℂ (gaussianCutoffCorrection b) := by
  have hmeas : Measurable (gaussianCutoff b) :=
    (rawGaussian_measurable b).indicator measurableSet_Ici
  have hbound : ∀ t : ℝ, ‖gaussianCutoff b t‖ ≤ (3*B)*Real.exp (-1*t) := by
    intro t
    by_cases ht : 1 ≤ t
    · simpa only [gaussianCutoff,indicator_of_mem (show t ∈ Ici (1:ℝ) from ht),neg_one_mul]
        using rawGaussian_top_bound B hB b hb ht
    · rw [gaussianCutoff,indicator_of_notMem (show t ∉ Ici (1:ℝ) from ht),norm_zero]
      positivity
  have hlocal : LocallyIntegrableOn (gaussianCutoff b) (Ioi (0:ℝ)) := by
    have hI : IntegrableOn (fun t : ℝ => (3*B)*Real.exp (-1*t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1:ℝ)<0) 0).const_mul _
    exact IntegrableOn.locallyIntegrableOn
      (hI.mono' hmeas.aestronglyMeasurable (Eventually.of_forall hbound))
  intro s
  have htop : Asymptotics.IsBigO atTop (gaussianCutoff b)
      (fun t : ℝ => Real.exp (-1*t)) := by
    apply Asymptotics.IsBigO.of_bound (3*B)
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact hbound t
  have hbot : Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (gaussianCutoff b)
      (fun t : ℝ => t ^ (-(s.re-1))) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht
    have hlt : t < (1:ℝ) := ht
    have hn : t ∉ Ici (1:ℝ) := fun hm => (not_le_of_gt hlt) (mem_Ici.mp hm)
    rw [gaussianCutoff,indicator_of_notMem hn,norm_zero,zero_mul]
  exact mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0:ℝ)<1)
    hlocal htop hbot (by linarith : s.re-1 < s.re)

theorem gaussian_cutoff_analyticAt {b : ℕ → ℂ} {B : ℝ} (hB : 0 < B)
    (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) (s : ℂ) :
    AnalyticAt ℂ (gaussianCutoffCorrection b) s :=
  (gaussian_cutoff_entire B hB b hb).analyticAt s

theorem gaussian_mellin_below_one {b : ℕ → ℂ} {B : ℝ} (hB : 0 < B)
    (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) {s F : ℂ} (hs : 2 < s.re)
    (hF : LSeriesHasSum b s F) :
    (∫ t in Ioo (0:ℝ) 1, (t:ℂ)^(s-1) • rawGaussian b t) =
      gaussianMultiplier s * F - gaussianCutoffCorrection b s := by
  let f : ℝ → ℂ := fun t => (t:ℂ)^(s-1) • rawGaussian b t
  have hInt : IntegrableOn f (Ioi 0) := rawGaussian_mellin_convergent B hB b hb hs
  have hsub : Ici (1:ℝ) ⊆ Ioi 0 := fun _ ht =>
    Set.mem_Ioi.mpr (zero_lt_one.trans_le (Set.mem_Ici.mp ht))
  have hdisj : Disjoint (Ioo (0:ℝ) 1) (Ici 1) :=
    Set.disjoint_left.mpr fun _ ht hu => (not_le_of_gt ht.2) hu
  have hunion : Set.Ioo (0:ℝ) 1 ∪ Set.Ici 1 = Set.Ioi (0:ℝ) := by
    ext t
    change (0 < t ∧ t < 1) ∨ 1 ≤ t ↔ 0 < t
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro ht
      rcases lt_or_ge t 1 with h|h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
  have hsplit := setIntegral_union hdisj measurableSet_Ici
    (hInt.mono_set Ioo_subset_Ioi_self) (hInt.mono_set hsub)
  rw [hunion] at hsplit
  have hcut : gaussianCutoffCorrection b s = ∫ t in Ici (1:ℝ), f t := by
    unfold gaussianCutoffCorrection mellin
    have he : (fun t : ℝ => (t:ℂ)^(s-1) • gaussianCutoff b t) =
        (Ici (1:ℝ)).indicator f := by
      funext t
      by_cases ht : t ∈ Ici (1:ℝ) <;> simp [gaussianCutoff,ht,f]
    rw [he,setIntegral_indicator measurableSet_Ici,inter_eq_right.mpr hsub]
  have hM : mellin (rawGaussian b) s = gaussianMultiplier s * F := by
    rw [rawGaussian_mellin B hB b hb hs,hF.LSeries_eq,gaussianMultiplier]
  change (∫ t in Ioi (0:ℝ), f t) = _ at hM
  change (∫ t in Ioo (0:ℝ) 1, f t) = _
  rw [hcut,← hM,hsplit,add_sub_cancel_right]

theorem gaussian_log_laplace_of_hasSum {b : ℕ → ℂ} {B : ℝ} (hB : 0 < B)
    (hb : ∀ n, ‖b n‖ ≤ B*(n:ℝ)) {s F : ℂ} (hs : 2 < s.re)
    (hF : LSeriesHasSum b s F) :
    (∫ u in Ioi (0:ℝ), rawGaussian b (Real.exp (-u)) *
        Complex.exp (-s*(u:ℂ))) =
      gaussianMultiplier s * F - gaussianCutoffCorrection b s := by
  let f : ℝ → ℂ := fun t => (t:ℂ)^(s-1) • rawGaussian b t
  have hder (u : ℝ) : HasDerivAt (fun v : ℝ => Real.exp (-v))
      (-Real.exp (-u)) u := by
    simpa only [Pi.neg_apply,id_eq,mul_neg,mul_one] using ((hasDerivAt_id u).neg.exp)
  have hinj : Set.InjOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by
    intro u _ v _ h
    exact neg_injective (Real.exp_injective h)
  have hchange := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi (a := (0:ℝ))) (fun u _ => (hder u).hasDerivWithinAt) hinj f
  rw [CylinderSmoothing.heat_inverse_log_image] at hchange
  rw [← gaussian_mellin_below_one hB hb hs hF]
  change _ = ∫ t in Ioo (0:ℝ) 1, f t
  rw [hchange]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only [f]
  rw [abs_neg,abs_of_pos (Real.exp_pos _),Complex.real_smul,smul_eq_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,
    Complex.ofReal_exp,Complex.ofReal_neg]
  rw [← mul_assoc,← Complex.exp_add,mul_comm]
  congr 1
  ring

def logGaussian (b : ℕ → ℝ) (u : ℝ) : ℝ :=
  (rawGaussian (fun n => (b n:ℂ)) (Real.exp (-u))).re * Real.exp (-u/2)

theorem log_gaussian_measurable (b : ℕ → ℝ) : Measurable (logGaussian b) := by
  unfold logGaussian
  exact (Complex.continuous_re.measurable.comp
    ((rawGaussian_measurable _).comp (by fun_prop))).mul (by fun_prop)

theorem log_gaussian_growth {b : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (hb : ∀ n, ‖(b n:ℂ)‖ ≤ B*(n:ℝ)) :
    ∃ C : ℝ, ∀ u ≥ (0:ℝ), |logGaussian b u| ≤ C*Real.exp (2*u) := by
  refine ⟨3*B,?_⟩
  intro u hu
  have he : (3*B)/(Real.exp (-u))^2 = (3*B)*Real.exp (2*u) := by
    rw [Real.exp_neg,inv_pow,div_inv_eq_mul,pow_two,← Real.exp_add,two_mul]
  have hnorm := rawGaussian_small_bound B hB (fun n => (b n:ℂ)) hb
    (Real.exp_pos (-u))
  have hsmall : Real.exp (-u/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc
    _ ≤ ‖rawGaussian (fun n => (b n:ℂ)) (Real.exp (-u))‖ := by
      unfold logGaussian
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hsmall).trans
        (Complex.abs_re_le_norm _)
    _ ≤ _ := by rw [← he]; exact hnorm

theorem log_gaussian_laplace_of_hasSum {b : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (hb : ∀ n, ‖(b n:ℂ)‖ ≤ B*(n:ℝ)) {z F : ℂ}
    (hs : 2 < (z+(1/2:ℂ)).re)
    (hF : LSeriesHasSum (fun n => (b n:ℂ)) (z+(1/2:ℂ)) F) :
    (∫ u in Ioi (0:ℝ), (logGaussian b u:ℂ)*Complex.exp (-z*(u:ℂ))) =
      gaussianMultiplier (z+(1/2:ℂ))*F -
        gaussianCutoffCorrection (fun n => (b n:ℂ)) (z+(1/2:ℂ)) := by
  rw [← gaussian_log_laplace_of_hasSum hB hb hs hF]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  change ((((rawGaussian (fun n => (b n:ℂ)) (Real.exp (-u))).re *
      Real.exp (-u/2) : ℝ):ℂ)*Complex.exp (-z*(u:ℂ))) =
      rawGaussian (fun n => (b n:ℂ)) (Real.exp (-u)) *
        Complex.exp (-(z+(1/2:ℂ))*(u:ℂ))
  rw [Complex.ofReal_mul,rawGaussian_real,Complex.ofReal_exp,mul_assoc,← Complex.exp_add]
  have he : ((-u/2:ℝ):ℂ) + -z*(u:ℂ) = -(z+(1/2:ℂ))*(u:ℂ) := by
    push_cast
    ring
  rw [he]

end
end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.rawGaussian_top_bound
#print axioms ERH.ExternalResearch.rawGaussian_small_bound
#print axioms ERH.ExternalResearch.rawGaussian_locallyIntegrable
#print axioms ERH.ExternalResearch.rawGaussian_mellin_convergent
#print axioms ERH.ExternalResearch.gaussian_cutoff_entire
#print axioms ERH.ExternalResearch.gaussian_cutoff_analyticAt
#print axioms ERH.ExternalResearch.gaussian_mellin_below_one
#print axioms ERH.ExternalResearch.gaussian_log_laplace_of_hasSum
#print axioms ERH.ExternalResearch.log_gaussian_measurable
#print axioms ERH.ExternalResearch.log_gaussian_growth
#print axioms ERH.ExternalResearch.log_gaussian_laplace_of_hasSum
