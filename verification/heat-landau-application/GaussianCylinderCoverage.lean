import CylinderSignedCoverage
import CylinderPlanimeter
import GaussianSignedFiniteTail
import GaussianAllFieldGrowth
import GaussianSuppliedERH

namespace ERH.ExternalResearch

open CylinderSignedCoverage Finset Set MeasureTheory
open scoped BigOperators
noncomputable section

/-- Compare against the original closed determinant area, including its
closing chord. A single active coefficient has a radial trajectory. -/
theorem closed_planimeter_one_ray (z : ℝ × ℝ) (s : ℕ → ℝ) (N : ℕ) :
    PrimeHorn.Planimeter.closedArea (fun k => (s k*z.1, s k*z.2)) N = 0 := by
  simp only [PrimeHorn.Planimeter.closedArea, PrimeHorn.Planimeter.radial_edge z,
    Finset.sum_const_zero, add_zero]

theorem signed_cell_reweight (c q l r : ℝ) (hlr : l < r) :
    (∫ u in l..r, c*Real.exp (-(1/2:ℝ)*u)) *
        (q / (2*(Real.exp (-l/2)-Real.exp (-r/2)))) = c*q := by
  rw [PrimeHorn.Planimeter.signed_cell_integral]
  let d := Real.exp (-l/2)-Real.exp (-r/2)
  have h : Real.exp (-r/2) < Real.exp (-l/2) := Real.exp_lt_exp.mpr (by linarith)
  have hd : 2*d ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr h.ne')
  change 2*c*d*(q/(2*d)) = c*q
  calc
    _ = c*(q/(2*d)*(2*d)) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hd]

def gaussianWeight (t x : ℝ) : ℝ :=
  Real.exp (-Real.pi * (x * t)^2)

def gaussianDropDensity (t x : ℝ) : ℝ :=
  2 * Real.pi * x * t^2 * gaussianWeight t x

theorem gaussian_interval_integral (t a b : ℝ) :
    (∫ x in a..b, gaussianDropDensity t x) = gaussianWeight t a - gaussianWeight t b := by
  have h (x : ℝ) : HasDerivAt (fun y => -gaussianWeight t y) (gaussianDropDensity t x) x := by
    have h₀ := (((((hasDerivAt_id x).mul_const t).pow 2).const_mul (-Real.pi)).exp).neg
    convert h₀ using 1
    · rfl
    · simp [gaussianWeight, gaussianDropDensity, id]
      ring
  have hc : Continuous (gaussianDropDensity t) := by unfold gaussianDropDensity gaussianWeight; fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable a b)
  convert hI using 1
  ring

/-- This uses the actual left endpoint in the exponential. On shifted
indices the left endpoint is a-1, and the estimate must use that value. -/
theorem gaussian_interval_drop_le {t a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    gaussianWeight t a - gaussianWeight t b ≤
      (b - a) * (2 * Real.pi * b * t^2 * gaussianWeight t a) := by
  have hc : Continuous (gaussianDropDensity t) := by unfold gaussianDropDensity gaussianWeight; fun_prop
  have hI := intervalIntegral.integral_mono_on (μ := volume) hab (hc.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b) (g := fun _ => 2 * Real.pi * b * t^2 * gaussianWeight t a)
    (fun x hx => by
      have hb := ha.trans hab
      have hw : gaussianWeight t x ≤ gaussianWeight t a := by
        unfold gaussianWeight
        apply Real.exp_le_exp.mpr
        have hsq := pow_le_pow_left₀ ha hx.1 2
        rw [mul_pow, mul_pow]
        nlinarith only [mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsq (sq_nonneg t)) Real.pi_pos.le]
      have hm : 2 * Real.pi * x * t^2 ≤ 2 * Real.pi * b * t^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 (by positivity)) (sq_nonneg t)
      exact mul_le_mul hm hw (by unfold gaussianWeight; positivity) (by positivity))
  rw [gaussian_interval_integral, intervalIntegral.integral_const, smul_eq_mul] at hI
  exact hI

theorem shifted_gaussian_claim_counterexample :
    4 * Real.pi * Real.exp (-Real.pi) < gaussianWeight 1 0 - gaussianWeight 1 1 := by
  have hπ := Real.pi_gt_three
  have hsum := Real.sum_le_exp_of_nonneg Real.pi_pos.le 4
  norm_num [Finset.sum_range_succ] at hsum
  have hpoly : 4 * Real.pi + 1 < Real.exp Real.pi := by
    nlinarith only [hsum, mul_pos Real.pi_pos (sub_pos.mpr hπ),
      mul_pos (mul_pos Real.pi_pos (sub_pos.mpr hπ)) (by positivity : 0 < Real.pi + 3)]
  have h := mul_lt_mul_of_pos_right hpoly (Real.exp_pos (-Real.pi))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  simpa [gaussianWeight, mul_add, add_mul] using (show
    4 * Real.pi * Real.exp (-Real.pi) < 1 - Real.exp (-Real.pi) from by linarith only [h])

theorem mellin_interval_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) :
    s * (∫ x : ℝ in a..b, (x : ℂ)^(-s-1)) = (a : ℂ)^(-s) - (b : ℂ)^(-s) := by
  by_cases hs : s = 0
  · simp [hs]
  have h0 : (0:ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun h => ha.not_ge h.1
  rw [integral_cpow (Or.inr ⟨by intro h; apply hs; linear_combination -h, h0⟩),
    show -s - 1 + 1 = -s by ring]
  field_simp
  ring

/-- Before the truncation boundary, these are the cells of the original
signed prime window, at the same activation and exit cutoffs. -/
theorem dyadic_cell_eq_original_window (b : ℕ → ℝ) {x : ℝ} (hx : 0 < x) {N : ℕ}
    (hN : ⌈x⌉₊ - 1 ≤ N) :
    dyadicCell b N (⌈x⌉₊ - 1) = DyadicPrimeWindow.window b x := by
  rw [DyadicPrimeWindow.window_eq_sum b hx.le]
  unfold dyadicCell signedCoverage
  simp only [id_eq, ← Finset.sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [cutoff_shell_membership hx n]
  constructor
  · rintro ⟨_,hn,ht⟩
    have hn' := (cutoff_shell_membership hx n).mpr ⟨hn,ht⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor hn'.2.le), hn, ht⟩
  · rintro ⟨_,hn,ht⟩
    exact ⟨by omega, hn, ht⟩

def gaussianEventReading (b : ℕ → ℝ) (N J : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u/2) * ∑ k ∈ range (2*N), dyadicCell b N k *
    (dyadicWeight (gaussianIndexWeight (Real.exp (-u))) J k -
      dyadicWeight (gaussianIndexWeight (Real.exp (-u))) J (k+1))

theorem gaussianEventReading_le_of_cell_upper {b A : ℕ → ℝ} (N J : ℕ) (u : ℝ)
    (hA : ∀ k ∈ range (2*N), dyadicCell b N k ≤ A k) :
    gaussianEventReading b N J u ≤ Real.exp (-u/2) * ∑ k ∈ range (2*N),
      A k * (dyadicWeight (gaussianIndexWeight (Real.exp (-u))) J k -
        dyadicWeight (gaussianIndexWeight (Real.exp (-u))) J (k+1)) := by
  have hq := dyadic_weight_antitone (gaussianIndexWeight_antitone (Real.exp_pos (-u)).le) J
  unfold gaussianEventReading
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum (fun k hk => mul_le_mul_of_nonneg_right (hA k hk)
      (sub_nonneg.mpr (hq (Nat.le_succ k))))) (Real.exp_pos _).le

theorem finiteGaussian_eq_dyadic_coverage (b : ℕ → ℝ) (t : ℝ) (N J : ℕ) :
    ∑ k ∈ range (2*N), dyadicCell b N k *
      (dyadicWeight (gaussianIndexWeight t) J k -
        dyadicWeight (gaussianIndexWeight t) J (k+1)) =
      finiteGaussian b t N - finiteGaussian b ((2:ℝ)^J*t) N := by
  rw [dyadic_coverage_evaluate]
  unfold finiteGaussian gaussianIndexWeight
  simp only [mul_sub, Finset.sum_sub_distrib, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h (n : ℕ) : (2:ℝ)^J*(n:ℝ)*t = (n:ℝ)*((2:ℝ)^J*t) := by ring
  simp_rw [h]

private theorem continuous_eventReading (b : ℕ → ℝ) (N J : ℕ) :
    Continuous (gaussianEventReading b N J) := by
  have h (a : ℝ) : Continuous (fun u => finiteGaussian b (a * Real.exp (-u)) N) := by
    unfold finiteGaussian
    exact continuous_finsetSum _ (fun _ _ => by fun_prop)
  have h₁ : Continuous (fun u => finiteGaussian b (Real.exp (-u)) N) := by simpa using h 1
  have he : gaussianEventReading b N J = fun u => Real.exp (-u/2) *
      (finiteGaussian b (Real.exp (-u)) N -
        finiteGaussian b ((2:ℝ)^J * Real.exp (-u)) N) := by
    funext u
    rw [gaussianEventReading, finiteGaussian_eq_dyadic_coverage]
  rw [he]
  exact (by fun_prop : Continuous (fun u : ℝ => Real.exp (-u/2))).mul (h₁.sub (h _))

theorem finiteGaussian_large_scale_le {b : ℕ → ℝ} {t₀ t : ℝ}
    (hb₀ : b 0 = 0) (hOne : ∀ n, b n ≤ 1)
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (N : ℕ) :
    finiteGaussian b t N ≤ ((N:ℝ)+1) * gaussianWeight t₀ 1 := by
  unfold finiteGaussian
  calc
    _ ≤ ∑ _n ∈ range (N+1), gaussianWeight t₀ 1 := by
      apply sum_le_sum
      intro n _
      by_cases hn₀ : n = 0
      · simp only [hn₀, hb₀, zero_mul, gaussianWeight]
        exact (Real.exp_pos _).le
      · have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn₀
        have hnt : t₀ ≤ (n:ℝ)*t :=
          ht.trans (by simpa using mul_le_mul_of_nonneg_right hn₁ (ht₀.trans ht))
        have hW : Real.exp (-Real.pi*((n:ℝ)*t)^2) ≤ gaussianWeight t₀ 1 := by
          unfold gaussianWeight
          rw [one_mul]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
            (pow_le_pow_left₀ ht₀ hnt 2) (neg_nonpos.mpr Real.pi_pos.le))
        exact (mul_le_of_le_one_left (Real.exp_pos _).le (hOne n)).trans hW
    _ = _ := by simp

/-- The only upper errors are the ordinary truncation and the final
dilated endpoint. Both are uniform on the same logarithmic window. -/
def gaussianEventError (U V : ℝ) (N J : ℕ) : ℝ :=
  Real.exp (-U/2) * (signedGaussianTailBudget N (Real.exp (-V)) +
    ((N:ℝ)+1) * gaussianWeight ((2:ℝ)^J * Real.exp (-V)) 1)

theorem logGaussian_le_eventReading {b : ℕ → ℝ} {B U V u : ℝ}
    (hb₀ : b 0 = 0) (hb : ∀ n, |b n| ≤ B*(n:ℝ))
    (hOne : ∀ n, b n ≤ 1)
    (hu : U ≤ u) (hv : u ≤ V) (N J : ℕ) :
    logGaussian b u ≤ gaussianEventReading b N J u + gaussianEventError U V N J := by
  have h₀ := logGaussian_signed_finite_window hb₀ hb hOne hu hv N
  have hscale : Real.exp (-u/2) ≤ Real.exp (-U/2) := Real.exp_le_exp.mpr (by linarith)
  have ht : (2:ℝ)^J * Real.exp (-V) ≤ (2:ℝ)^J * Real.exp (-u) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hv)) (by positivity)
  let E := ((N:ℝ)+1) * gaussianWeight ((2:ℝ)^J * Real.exp (-V)) 1
  have hE : 0 ≤ E := by unfold E gaussianWeight; positivity
  have hD : finiteGaussian b ((2:ℝ)^J * Real.exp (-u)) N ≤ E :=
    finiteGaussian_large_scale_le hb₀ hOne (by positivity) ht N
  have hd := (mul_le_mul_of_nonneg_left hD (Real.exp_pos (-u/2)).le).trans
    (mul_le_mul_of_nonneg_right hscale hE)
  rw [gaussianEventReading, finiteGaussian_eq_dyadic_coverage, gaussianEventError]
  dsimp only [E] at hd
  linarith only [h₀, hd]

theorem windowPositiveArea_le_eventReading {b : ℕ → ℝ} {B U δ : ℝ}
    (hb₀ : b 0 = 0) (hb : ∀ n, |b n| ≤ B*(n:ℝ))
    (hOne : ∀ n, b n ≤ 1)
    (hS : LSeriesSummable (fun n => (b n:ℂ)) 2) (N J : ℕ) :
    DyadicPrimeWindow.windowPositiveArea (logGaussian b) 0 δ U ≤
      DyadicPrimeWindow.windowPositiveArea
        (fun u => gaussianEventReading b N J u + gaussianEventError U ((1+δ)*U) N J) 0 δ U := by
  let V := (1+δ)*U
  have hc : Continuous (fun u => gaussianEventReading b N J u + gaussianEventError U V N J) :=
    (continuous_eventReading b N J).add continuous_const
  simp only [DyadicPrimeWindow.windowPositiveArea, zero_mul, neg_zero, Real.exp_zero, mul_one]
  refine setIntegral_mono_on (logGaussian_positive_integrable hS U V)
    (hc.max continuous_const).integrableOn_Icc measurableSet_Icc ?_
  intro u hu
  exact max_le_max (logGaussian_le_eventReading hb₀ hb hOne hu.1 hu.2 N J) le_rfl

def CofinalCellGaussianBudget (b : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ,
    ∃ U ≥ U₀, ∃ N J : ℕ,
      DyadicPrimeWindow.windowPositiveArea (fun u =>
        gaussianEventReading b N J u + gaussianEventError U ((1+δ)*U) N J) 0 δ U ≤
          Real.exp (κ*U)

end
end ERH.ExternalResearch

namespace FieldTarget

open Complex ArtinPrimitiveRootsConjecture ERH.ExternalResearch DyadicPrimeWindow
open scoped Classical
noncomputable section

variable (K : Type) [Field K] [NumberField K]

def allFieldHigherPrimePowers (n : ℕ) : ℝ :=
  if n.Prime then 0 else numberFieldMangoldt K n

def allFieldFullGaussianCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else 1 - numberFieldMangoldt K n

theorem allFieldGaussian_prime_power_split (n : ℕ) :
    allFieldGaussianCoeff K n =
      allFieldFullGaussianCoeff K n + allFieldHigherPrimePowers K n := by
  by_cases hz : n = 0
  · subst n
    have hΛ := numberFieldMangoldt_off_primePowers K (not_isPrimePow_zero (R := ℕ))
    simp [allFieldGaussianCoeff, allFieldFullGaussianCoeff, allFieldHigherPrimePowers, hΛ]
  · by_cases h : n.Prime <;> simp [allFieldGaussianCoeff, allFieldFullGaussianCoeff,
      allFieldHigherPrimePowers, GaussianCenteredHistoric.centeredDedekindPrimeScore, hz, h]

theorem allFieldHigherPrimePowers_nonneg (n : ℕ) : 0 ≤ allFieldHigherPrimePowers K n := by
  unfold allFieldHigherPrimePowers
  split_ifs
  · exact le_rfl
  · exact (numberFieldMangoldt_degree_bound K n).1

theorem allFieldHigherPrimePowers_summable {s : ℂ} (hs : 1/2 < s.re) :
    LSeriesSummable (fun n => (allFieldHigherPrimePowers K n:ℂ)) s := by
  have hEq : (fun n => (allFieldHigherPrimePowers K n:ℂ)) =
      RationalPrimePowers.higherCoefficients (GaussianCenteredHistoric.fieldCoeff K) := by
    funext n
    by_cases hp : n.Prime
    · simp [allFieldHigherPrimePowers, RationalPrimePowers.higherCoefficients,
        RationalPrimePowers.higherSupport, hp]
    · by_cases hn : IsPrimePow n
      · simp [allFieldHigherPrimePowers, RationalPrimePowers.higherCoefficients,
          RationalPrimePowers.higherSupport, hp, hn]
      · simp [allFieldHigherPrimePowers, RationalPrimePowers.higherCoefficients,
          RationalPrimePowers.higherSupport, hp, hn, numberFieldMangoldt_off_primePowers K hn]
  rw [hEq]
  exact RationalPrimePowers.correction_summable (Nat.cast_nonneg _)
    (GaussianCenteredHistoric.fieldCoeff_le K) hs

theorem allFieldFullGaussian_summable_two :
    LSeriesSummable (fun n => (allFieldFullGaussianCoeff K n:ℂ)) 2 := by
  have he : (fun n => (allFieldFullGaussianCoeff K n:ℂ)) =
      (fun n => (allFieldGaussianCoeff K n:ℂ)) -
        (fun n => (allFieldHigherPrimePowers K n:ℂ)) := by
    funext n
    rw [Pi.sub_apply, allFieldGaussian_prime_power_split K n, Complex.ofReal_add, add_sub_cancel_right]
  rw [he]
  exact (allFieldGaussian_summable K).sub
    (allFieldHigherPrimePowers_summable K (by norm_num))

theorem allFieldGaussian_reading_split (u : ℝ) :
    logGaussian (allFieldGaussianCoeff K) u =
      logGaussian (allFieldFullGaussianCoeff K) u + logGaussian (allFieldHigherPrimePowers K) u := by
  rw [show allFieldGaussianCoeff K = fun n => allFieldFullGaussianCoeff K n +
      allFieldHigherPrimePowers K n from funext (allFieldGaussian_prime_power_split K)]
  exact logGaussian_add_of_lseries (allFieldFullGaussian_summable_two K)
    (allFieldHigherPrimePowers_summable K (by norm_num)) u

theorem allFieldHigherPrimePowers_reading_nonneg (u : ℝ) :
    0 ≤ logGaussian (allFieldHigherPrimePowers K) u := by
  unfold logGaussian rawGaussian
  rw [show (∑' n : ℕ+, (allFieldHigherPrimePowers K n:ℂ) *
      (gaussianMonomial (0:Fin 2) ((n:ℝ)*Real.exp (-u)):ℂ)) =
      ((∑' n : ℕ+, allFieldHigherPrimePowers K n *
        gaussianMonomial (0:Fin 2) ((n:ℝ)*Real.exp (-u)) : ℝ):ℂ) by
    simp only [Complex.ofReal_tsum, Complex.ofReal_mul], Complex.ofReal_re]
  refine mul_nonneg (tsum_nonneg (fun n => ?_)) (Real.exp_pos _).le
  simp only [gaussianMonomial, Fin.val_zero, pow_zero, one_mul]
  exact mul_nonneg (allFieldHigherPrimePowers_nonneg K n) (Real.exp_pos _).le

theorem allFieldHigherPrimePowers_subexponential {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ u ≥ (0:ℝ), |logGaussian (allFieldHigherPrimePowers K) u| ≤
      C * Real.exp (ε*u) := by
  let θ := 1/2 + min ε 1
  have hθ : 1/2 < θ := by dsimp [θ]; linarith [lt_min hε zero_lt_one]
  have hθ' : θ ≤ 2 := by dsimp [θ]; linarith [min_le_right ε (1:ℝ)]
  let C := gaussianLSeriesMass (fun n => (allFieldHigherPrimePowers K n:ℂ)) θ
  have hC : 0 ≤ C := gaussianLSeriesMass_nonneg _ _
  refine ⟨C,hC,fun u hu => ?_⟩
  have hS : LSeriesSummable (fun n => (allFieldHigherPrimePowers K n:ℂ)) (θ:ℂ) :=
    allFieldHigherPrimePowers_summable K (by simpa using hθ)
  have hr : θ - 1/2 ≤ ε := by dsimp [θ]; linarith [min_le_left ε (1:ℝ)]
  exact (logGaussian_absMass (by linarith) hθ' hS u).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr hu)) hC)

set_option maxHeartbeats 1200000 in
theorem allField_full_prime_gaussian_area_equiv :
    GaussianAreaBudget (allFieldFullGaussianCoeff K) ↔ AllFieldGaussianAreaBudget K := by
  have he {ε : ℝ} (hε : 0 < ε) :
      ∃ C ≥ (0:ℝ), ∀ u ≥ (0:ℝ),
        |logGaussian (allFieldGaussianCoeff K) u - logGaussian (allFieldFullGaussianCoeff K) u| ≤
          C * Real.exp (ε*u) := by
    obtain ⟨C,hC,h⟩ := allFieldHigherPrimePowers_subexponential K hε
    exact ⟨C,hC,fun u hu => by rw [allFieldGaussian_reading_split, add_sub_cancel_left]; exact h u hu⟩
  change GaussianAreaBudget (allFieldFullGaussianCoeff K) ↔ GaussianAreaBudget (allFieldGaussianCoeff K)
  refine ⟨gaussian_area_transfer (allFieldGaussian_summable K) (allFieldFullGaussian_summable_two K)
    (fun _ hε => he hε), gaussian_area_transfer (allFieldFullGaussian_summable_two K)
      (allFieldGaussian_summable K) ?_⟩
  intro ε hε
  obtain ⟨C,hC,h⟩ := he hε
  exact ⟨C,hC,fun u hu => by rw [abs_sub_comm]; exact h u hu⟩

set_option maxHeartbeats 1200000 in
/-- One common window and one signed coverage evaluation. The only extra
terms at the integration step are explicit truncation errors. -/
theorem allFieldGaussianAreaBudget_of_event_cells
    (h : CofinalCellGaussianBudget (allFieldGaussianCoeff K)) :
    AllFieldGaussianAreaBudget K := by
  intro κ hκ hκ'
  obtain ⟨δ,hδ,hW⟩ := h κ hκ hκ'
  refine ⟨δ,hδ,fun U₀ => ?_⟩
  obtain ⟨U,hU,N,J,hb⟩ := hW U₀
  refine ⟨U,hU,?_⟩
  apply le_trans (windowPositiveArea_le_eventReading (allFieldGaussianCoeff_zero K)
    (fun n => by simpa only [Complex.norm_real, Real.norm_eq_abs] using allFieldGaussianCoeff_bound K n)
    (allFieldGaussianCoeff_le_one K) (allFieldGaussian_summable K) N J) hb

theorem supplied_erh_of_all_field_gaussian_event_cells
    (h : ∀ (L : Type) [Field L] [NumberField L],
      CofinalCellGaussianBudget (allFieldGaussianCoeff L)) :
    ExtendedRiemannHypothesis.Statement :=
  supplied_erh_of_all_field_gaussian_areas (fun L _ _ => allFieldGaussianAreaBudget_of_event_cells L (h L))

end
end FieldTarget

#print axioms ERH.ExternalResearch.closed_planimeter_one_ray
#print axioms ERH.ExternalResearch.signed_cell_reweight
#print axioms ERH.ExternalResearch.gaussian_interval_integral
#print axioms ERH.ExternalResearch.gaussian_interval_drop_le
#print axioms ERH.ExternalResearch.shifted_gaussian_claim_counterexample
#print axioms ERH.ExternalResearch.mellin_interval_integral
#print axioms ERH.ExternalResearch.dyadic_cell_eq_original_window
#print axioms ERH.ExternalResearch.finiteGaussian_eq_dyadic_coverage
#print axioms ERH.ExternalResearch.gaussianEventReading_le_of_cell_upper
#print axioms ERH.ExternalResearch.finiteGaussian_large_scale_le
#print axioms ERH.ExternalResearch.logGaussian_le_eventReading
#print axioms ERH.ExternalResearch.windowPositiveArea_le_eventReading
#print axioms FieldTarget.allFieldGaussian_prime_power_split
#print axioms FieldTarget.allFieldHigherPrimePowers_summable
#print axioms FieldTarget.allFieldGaussian_reading_split
#print axioms FieldTarget.allFieldHigherPrimePowers_reading_nonneg
#print axioms FieldTarget.allFieldHigherPrimePowers_subexponential
#print axioms FieldTarget.allField_full_prime_gaussian_area_equiv
#print axioms FieldTarget.allFieldGaussianAreaBudget_of_event_cells
#print axioms FieldTarget.supplied_erh_of_all_field_gaussian_event_cells
