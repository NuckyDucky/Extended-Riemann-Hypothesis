import GaussianCutoff

/-! Control a Gaussian reading by its actual absolutely convergent
Dirichlet mass, at any real exponent between zero and two. -/
namespace ERH.ExternalResearch
open Complex MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

def gaussianLSeriesMass (b : ℕ → ℂ) (θ : ℝ) : ℝ :=
  ∑' n : ℕ+, ‖LSeries.term b (θ:ℂ) n‖

theorem gaussianLSeriesMass_nonneg (b : ℕ → ℂ) (θ : ℝ) :
    0 ≤ gaussianLSeriesMass b θ := tsum_nonneg fun _ => norm_nonneg _

theorem gaussian_atom_power_bound {y θ : ℝ} (hy : 0 < y)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 2) :
    y^θ * Real.exp (-Real.pi*y^2) ≤ 1 := by
  by_cases h : y ≤ 1
  · calc
      _ ≤ 1 * Real.exp (-Real.pi*y^2) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_one hy.le h hθ) (Real.exp_pos _).le
      _ ≤ 1 := by
        rw [one_mul]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg y)))
  · have h1 : 1 ≤ y := le_of_lt (lt_of_not_ge h)
    have hp : y^θ ≤ y^2 := by
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le h1 hθ'
    have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hE : y^2 ≤ Real.exp (Real.pi*y^2) := by
      have h := mul_le_mul_of_nonneg_right hπ (sq_nonneg y)
      linarith [Real.add_one_le_exp (Real.pi*y^2)]
    calc
      _ ≤ y^2 * Real.exp (-Real.pi*y^2) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ ≤ Real.exp (Real.pi*y^2) * Real.exp (-Real.pi*y^2) :=
        mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

theorem gaussian_term_mass_bound (b : ℕ → ℂ) (n : ℕ+) {t θ : ℝ}
    (ht : 0 < t) (hθ : 0 ≤ θ) (hθ' : θ ≤ 2) :
    ‖b n * (gaussianMonomial (0:Fin 2) ((n:ℝ)*t):ℂ)‖ ≤
      ‖LSeries.term b (θ:ℂ) n‖ / t^θ := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hnθ := Real.rpow_pos_of_pos hn θ
  have htθ := Real.rpow_pos_of_pos ht θ
  have hM := gaussian_atom_power_bound (mul_pos hn ht) hθ hθ'
  rw [LSeries.norm_term_eq,ite_eq_right (Nat.ne_of_gt n.pos),Complex.ofReal_re]
  change _ ≤ ‖b n‖ / (n:ℝ)^θ / t^θ
  have he : gaussianMonomial (0:Fin 2) ((n:ℝ)*t) =
      Real.exp (-Real.pi*((n:ℝ)*t)^2) := by simp [gaussianMonomial]
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ = (‖b n‖ / (n:ℝ)^θ / t^θ) *
        (((n:ℝ)*t)^θ * Real.exp (-Real.pi*((n:ℝ)*t)^2)) := by
      rw [Real.mul_rpow hn.le ht.le]
      field_simp [hnθ.ne',htθ.ne']
      all_goals ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hM

theorem rawGaussian_summable_of_lseries {b : ℕ → ℂ} {θ t : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 2)
    (hF : LSeriesSummable b (θ:ℂ)) (ht : 0 < t) :
    Summable (fun n : ℕ+ => b n * (gaussianMonomial (0:Fin 2) ((n:ℝ)*t):ℂ)) := by
  have hS : Summable (fun n : ℕ+ => ‖LSeries.term b (θ:ℂ) n‖) :=
    hF.norm.comp_injective (show Function.Injective (fun n : ℕ+ => (n:ℕ)) from Subtype.coe_injective)
  exact Summable.of_norm_bounded (hS.div_const (t^θ))
    (fun n => gaussian_term_mass_bound b n ht hθ hθ')

theorem rawGaussian_bound_of_lseries {b : ℕ → ℂ} {θ t : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 2)
    (hF : LSeriesSummable b (θ:ℂ)) (ht : 0 < t) :
    ‖rawGaussian b t‖ ≤ gaussianLSeriesMass b θ / t^θ := by
  have hS : Summable (fun n : ℕ+ => ‖LSeries.term b (θ:ℂ) n‖) :=
    hF.norm.comp_injective (show Function.Injective (fun n : ℕ+ => (n:ℕ)) from Subtype.coe_injective)
  have hG := rawGaussian_summable_of_lseries hθ hθ' hF ht
  unfold rawGaussian gaussianLSeriesMass
  calc
    _ ≤ ∑' n : ℕ+, ‖b n * (gaussianMonomial (0:Fin 2) ((n:ℝ)*t):ℂ)‖ :=
      norm_tsum_le_tsum_norm hG.norm
    _ ≤ ∑' n : ℕ+, ‖LSeries.term b (θ:ℂ) n‖ / t^θ :=
      hG.norm.tsum_le_tsum (fun n => gaussian_term_mass_bound b n ht hθ hθ') (hS.div_const _)
    _ = _ := tsum_div_const

theorem logGaussian_absMass {b : ℕ → ℝ} {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 2)
    (hF : LSeriesSummable (fun n => (b n:ℂ)) (θ:ℂ)) (u : ℝ) :
    |logGaussian b u| ≤ gaussianLSeriesMass (fun n => (b n:ℂ)) θ *
      Real.exp ((θ-1/2)*u) := by
  have h := rawGaussian_bound_of_lseries hθ hθ' hF (Real.exp_pos (-u))
  unfold logGaussian
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ ‖rawGaussian (fun n => (b n:ℂ)) (Real.exp (-u))‖ * Real.exp (-u/2) :=
      mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (Real.exp_pos _).le
    _ ≤ (gaussianLSeriesMass (fun n => (b n:ℂ)) θ / (Real.exp (-u))^θ) *
        Real.exp (-u/2) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_mul,div_eq_mul_inv,← Real.exp_neg,mul_assoc,← Real.exp_add]
      congr 2
      ring

theorem logGaussian_positive_integrable {b : ℕ → ℝ}
    (hF : LSeriesSummable (fun n => (b n:ℂ)) 2) (a d : ℝ) :
    IntegrableOn (fun u => max (logGaussian b u) 0) (Icc a d) := by
  let C := gaussianLSeriesMass (fun n => (b n:ℂ)) 2
  have hC : Continuous (fun u : ℝ => C*Real.exp ((2-1/2)*u)) := by fun_prop
  have hg : Measurable (fun u => max (logGaussian b u) 0) :=
    (log_gaussian_measurable b).max measurable_const
  refine hC.integrableOn_Icc.mono' hg.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro u
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans
    (logGaussian_absMass (by norm_num : (0:ℝ) ≤ 2) le_rfl
      (by simpa using hF) u)

theorem logGaussian_add_of_lseries {b c : ℕ → ℝ}
    (hb : LSeriesSummable (fun n => (b n:ℂ)) 2)
    (hc : LSeriesSummable (fun n => (c n:ℂ)) 2) (u : ℝ) :
    logGaussian (fun n => b n+c n) u = logGaussian b u + logGaussian c u := by
  let t := Real.exp (-u)
  have hb' := rawGaussian_summable_of_lseries (by norm_num : (0:ℝ) ≤ 2)
    le_rfl (by simpa using hb : LSeriesSummable (fun n => (b n:ℂ)) ((2:ℝ):ℂ)) (Real.exp_pos (-u))
  have hc' := rawGaussian_summable_of_lseries (by norm_num : (0:ℝ) ≤ 2)
    le_rfl (by simpa using hc : LSeriesSummable (fun n => (c n:ℂ)) ((2:ℝ):ℂ)) (Real.exp_pos (-u))
  have he : rawGaussian (fun n => ((b n+c n:ℝ):ℂ)) t =
      rawGaussian (fun n => (b n:ℂ)) t + rawGaussian (fun n => (c n:ℂ)) t := by
    unfold rawGaussian
    simp only [Complex.ofReal_add,add_mul]
    exact hb'.tsum_add hc'
  unfold logGaussian
  rw [show Real.exp (-u) = t from rfl,he,Complex.add_re,add_mul]

end
end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.gaussianLSeriesMass_nonneg
#print axioms ERH.ExternalResearch.gaussian_atom_power_bound
#print axioms ERH.ExternalResearch.gaussian_term_mass_bound
#print axioms ERH.ExternalResearch.rawGaussian_summable_of_lseries
#print axioms ERH.ExternalResearch.rawGaussian_bound_of_lseries
#print axioms ERH.ExternalResearch.logGaussian_absMass
#print axioms ERH.ExternalResearch.logGaussian_positive_integrable
#print axioms ERH.ExternalResearch.logGaussian_add_of_lseries
