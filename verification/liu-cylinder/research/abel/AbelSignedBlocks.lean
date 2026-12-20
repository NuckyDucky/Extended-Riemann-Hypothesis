import AbelSquareMesh
import Mathlib.Tactic.LinearCombination

/-! Signed dyadic square samples for the compact field test. -/
noncomputable section
namespace FieldTarget.Abel
open ArtinPrimitiveRootsConjecture AbelOscillation Filter Asymptotics Complex MeasureTheory
open scoped Topology ComplexConjugate
open private test test_eq step base multiplier test_transform multiplied_ode multiplier_ne from AbelShell
open private fieldSeries from FieldAbel

variable (K : Type*) [Field K] [NumberField K]

private def primitive (g : ℝ → ℂ) (x : ℝ) := ∫ t in Set.Ioc 0 x, g t

private lemma local_of_conv {g : ℝ → ℂ} {s : ℂ} (h : MellinConvergent g s) :
    LocallyIntegrableOn g (Set.Ioi 0) := by
  have hc : ContinuousOn (fun x : ℝ => (x : ℂ)^(1-s)) (Set.Ioi 0) :=
    fun x hx => (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hx))).continuousWithinAt
  unfold MellinConvergent at h
  have hl := h.locallyIntegrableOn.mul_continuousOn hc isOpen_Ioi.isLocallyClosed
  have he : Set.EqOn (fun x : ℝ => ((x : ℂ)^(s-1) • g x) * (x : ℂ)^(1-s)) g (Set.Ioi 0) := by
    intro x hx
    dsimp only
    rw [smul_eq_mul, mul_right_comm, ← cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx)),
      show s-1+(1-s)=0 by ring, cpow_zero, one_mul]
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k hk hc
  exact (hl.integrableOn_compact_subset hk hc).congr_fun (he.mono hk) hc.measurableSet

/-- A primitive buys cancellation of the signs. I justify the Mellin identity
by absolute Fubini only on the initial right half-plane. -/
private lemma primitive_transform {g : ℝ → ℂ} {z : ℂ}
    (hz : z.re < 0) (hg : MellinConvergent g (z+1)) :
    MellinConvergent (primitive g) z ∧ mellin g (z+1) = -z * mellin (primitive g) z := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let f (y x : ℝ) : ℂ := if y < x then (x : ℂ)^(z-1) * g y else 0
  have hc : ContinuousOn (fun x : ℝ => (x : ℂ)^(z-1)) (Set.Ioi 0) :=
    fun x hx => (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hx))).continuousWithinAt
  have ha : AEStronglyMeasurable (Function.uncurry f) (μ.prod μ) := by
    have h₁ : AEStronglyMeasurable (fun p : ℝ × ℝ => (p.2 : ℂ)^(z-1)) (μ.prod μ) :=
      (hc.aestronglyMeasurable measurableSet_Ioi).comp_snd
    have h₂ : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1) (μ.prod μ) :=
      (local_of_conv hg).aestronglyMeasurable.comp_fst
    exact (h₁.mul h₂).indicator (measurableSet_lt measurable_fst measurable_snd)
  have hslice (y : ℝ) : f y = (Set.Ioi y).indicator (fun x : ℝ => (x : ℂ)^(z-1) * g y) := by
    ext x : 1
    simp [f, Set.indicator]
  have hrr {y : ℝ} (hy : 0 < y) : μ.restrict (Set.Ioi y) = volume.restrict (Set.Ioi y) := by
    rw [show μ = volume.restrict (Set.Ioi 0) from rfl, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hy.le)]
  have hz' : (z-1).re < -1 := by simp; linarith
  have hi : Integrable (Function.uncurry f) (μ.prod μ) := by
    apply (integrable_prod_iff ha).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      change Integrable (f y) μ
      rw [hslice, integrable_indicator_iff measurableSet_Ioi, IntegrableOn, hrr hy]
      exact (integrableOn_Ioi_cpow_of_lt hz' hy).mul_const _
    · unfold MellinConvergent IntegrableOn at hg
      refine (hg.norm.div_const (-z.re)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      change 0 < y at hy
      change ‖(y : ℂ)^(z+1-1) • g y‖ / -z.re = ∫ x, ‖f y x‖ ∂μ
      rw [hslice]
      simp only [norm_indicator_eq_indicator_norm, norm_mul]
      rw [integral_indicator measurableSet_Ioi, hrr hy, integral_mul_const,
        add_sub_cancel_right, norm_smul, norm_cpow_eq_rpow_re_of_pos hy]
      have he : ∫ x in Set.Ioi y, ‖(x : ℂ)^(z-1)‖ = -(y^z.re)/z.re := by
        rw [setIntegral_congr_fun measurableSet_Ioi
          (g := fun x => x ^ (z-1).re) (fun x hx =>
            norm_cpow_eq_rpow_re_of_pos (hy.trans hx) _),
          integral_Ioi_rpow_of_lt hz' hy]
        simp
      rw [he]
      ring
  have hback (x : ℝ) : (∫ y, f y x ∂μ) = (x : ℂ)^(z-1) • primitive g x := by
    have he : (fun y => f y x) = (Set.Iio x).indicator (fun y => (x : ℂ)^(z-1) * g y) := by
      ext y : 1
      simp [f, Set.indicator]
    rw [he, integral_indicator measurableSet_Iio, show μ = volume.restrict (Set.Ioi 0) from rfl,
      Measure.restrict_restrict measurableSet_Iio, Set.inter_comm,
      Set.Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, integral_const_mul,
      smul_eq_mul, primitive]
  refine ⟨hi.integral_prod_right.congr (Eventually.of_forall hback), ?_⟩
  have hswap := integral_integral_swap (f := f) hi
  rw [show mellin (primitive g) z = ∫ x, ∫ y, f y x ∂μ ∂μ by
    simp_rw [hback]; rfl, ← hswap, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change (y:ℂ)^(z+1-1) • g y = -z * ∫ x, f y x ∂μ
  rw [hslice, integral_indicator measurableSet_Ioi, hrr hy,
    integral_mul_const, integral_Ioi_cpow_of_lt hz' hy,
    sub_add_cancel, add_sub_cancel_right, smul_eq_mul]
  have hne : z ≠ 0 := by rintro rfl; norm_num at hz
  field_simp

private def sample (x : ℝ) := test K (x^2)

private lemma sample_transform {s : ℂ} (hs : 3 < s.re) :
    HasMellin (sample K) (1-2*s+1)
      ((2:ℂ)⁻¹ * (multiplier s * ray (rem (coeff K) 0) (1-s))) := by
  have he : (1-2*s+1)/(↑(2 : ℝ) : ℂ) = 1-s := by push_cast; ring
  have he' : sample K = fun x => test K (x^(2 : ℝ)) := by
    ext x : 1
    rw [sample, Real.rpow_two]
  rw [he']
  constructor
  · rw [MellinConvergent.comp_rpow (by norm_num : (2 : ℝ) ≠ 0), he]
    exact (test_transform K hs).1
  rw [mellin_comp_rpow, he, (test_transform K hs).2, abs_of_pos (by norm_num : (2:ℝ)>0),
    ← Complex.coe_smul]
  push_cast
  rfl

private def mass := primitive (sample K)

private lemma mass_loc : LocallyIntegrableOn (mass K) (Set.Ioi 0) :=
  local_of_conv (primitive_transform (z := 1-2*4) (by norm_num)
    (sample_transform K (s := 4) (by norm_num)).1).1

private lemma mass_zero {x : ℝ} (hx : x < 1) : mass K x = 0 := by
  unfold mass primitive
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  obtain ⟨h₀,h₁⟩ := ht
  have h : ¬1 < t^2 := by nlinarith
  have hh : ¬1 < 1/2*t^2 := by linarith
  have hhh : ¬1 < 1/2*(1/2*t^2) := by linarith
  simp only [sample, test, step, base, Set.indicator, Set.mem_Ioi, h, hh, hhh, ↓reduceIte]
  simp

private def massDrive (s : ℂ) :=
  (-2)*s*(s-1)*(1-2*s)*mellin (mass K) (1-2*s)+multiplier s

set_option maxHeartbeats 800000 in
private lemma mass_diff {a : ℝ} (h : mass K =O[atTop] (· ^ a : ℝ → ℝ)) :
    DifferentiableOn ℂ (massDrive K) {s | (1+a)/2 < s.re} := by
  intro s hs
  change (1+a)/2 < s.re at hs
  have ht : mass K =O[atTop] (· ^ (- -a) : ℝ → ℝ) := by rwa [neg_neg]
  have hb : mass K =O[𝓝[>] 0] (· ^ (-((1-2*s).re-1)) : ℝ → ℝ) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with x hx
    rw [mass_zero K hx, norm_zero, one_mul]
    exact norm_nonneg _
  have hd := mellin_differentiableAt_of_isBigO_rpow (mass_loc K) ht
    (s := 1-2*s) (by simp; linarith) hb (by linarith)
  have hi := (hasDerivAt_id' s).differentiableAt
  have hc := (hi.const_mul 2).const_sub 1
  have hM : DifferentiableAt ℂ multiplier s := by
    have hn : (1/2 : ℂ) ≠ 0 := by norm_num
    exact ((hi.const_cpow (.inl hn)).const_sub 1).mul
      (((hi.sub_const 1).const_cpow (.inl hn)).const_sub 1)
  exact (((((hi.const_mul (-2)).mul (hi.sub_const 1)).mul hc).mul
    (hd.comp s hc)).add hM).differentiableWithinAt

private theorem zero_free_of_mass {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {a : ℝ} (h : mass K =O[atTop] (· ^ a : ℝ → ℝ))
    {w : ℂ} (hw : (1+a)/2 < w.re) (h₀ : 0 < w.re) (h₁ : w.re < 1) : Z w ≠ 0 := by
  obtain ⟨F,hF,he⟩ := exists_entire_dedekind_regularization hZ
  have hn : F 4 ≠ 0 := by
    rw [he _ (by norm_num), hZ.2 _ (by norm_num)]
    exact mul_ne_zero (by norm_num)
      (dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K (s := 4) (by norm_num)).1
  have hmain : ∀ s : ℂ, 3 < s.re → multiplier s * deriv F s = -(massDrive K s * F s) := by
    intro s hs
    have ht := transform (Nat.cast_nonneg (Module.finrank ℚ K)) (fun n => (coeff_bounds K n).2) 0 hs
    obtain ⟨hi,hg⟩ := sample_transform K hs
    have hu := (primitive_transform (z := 1-2*s) (by simp; linarith) hi).2
    rw [hg] at hu
    rw [fieldSeries K hZ he s hs, ← ht, massDrive, mass, regularPart]
    linear_combination (-2*s*(s-1)*F s) * hu
  have hf := multiplied_ode (hw.trans h₁) hF (mass_diff K h) hn hmain hw (multiplier_ne h₀ h₁)
  intro hz
  apply hf
  have hne : w ≠ 1 := by rintro rfl; norm_num at h₁
  rw [he w hne, hz, mul_zero]

#print axioms zero_free_of_mass
open ArithmeticFunction Finset

private lemma sample_integrable {x y : ℝ} (hx : 0 < x) :
    IntegrableOn (sample K) (Set.Ioc x y) := by
  have hl := local_of_conv (sample_transform K (s := 4) (by norm_num)).1
  have hi : IntegrableOn (sample K) (Set.Icc x y) :=
    hl.integrableOn_compact_subset (fun _ ht => hx.trans_le ht.1) isCompact_Icc
  exact hi.mono_set Set.Ioc_subset_Icc_self

private lemma mass_sub {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    mass K y - mass K x = ∫ t in Set.Ioc x y, sample K t := by
  have h₀ : IntegrableOn (sample K) (Set.Ioc 0 1) := by
    refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ioc
    obtain ⟨h₀,h₁⟩ := ht
    have h : ¬1 < t^2 := by nlinarith
    have hh : ¬1 < 1/2*t^2 := by linarith
    have hhh : ¬1 < 1/2*(1/2*t^2) := by linarith
    simp only [sample, test, step, base, Set.indicator, Set.mem_Ioi, h, hh, hhh, ↓reduceIte]
    simp
  have hi : IntegrableOn (sample K) (Set.Ioc 0 x) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hx]
    exact h₀.union (sample_integrable K zero_lt_one)
  unfold mass primitive
  rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le_one.trans hx) hxy,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi
      (sample_integrable K (zero_lt_one.trans_le hx)), add_sub_cancel_left]

private def limitCost := meshCost K + |Real.log 2 / 2|

private lemma cost_nonneg : 0 ≤ limitCost K := add_nonneg (meshCost_nonneg K) (abs_nonneg _)

private lemma sample_bound {x : ℝ} (hx : 3 ≤ x) : ‖sample K x‖ ≤ limitCost K := by
  have hx4 : 4 < x^2 := by nlinarith
  have hy : 0 < x^2 := by linarith
  rw [sample, test_eq K hx4, norm_real, shell, limitCost]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (by rw [Real.norm_eq_abs]))
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 ≤ d := Nat.cast_nonneg _
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊x^2⌋₊, (d * vonMangoldt n) * (2/x^2) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
      have ht := tent_nonneg (mem_Icc.mp hn).1 ((Nat.le_floor_iff hy.le).mp (mem_Icc.mp hn).2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (coeff_bounds K n).1 ht)]
      exact mul_le_mul (coeff_majorant K n) (tent_le hy n) ht
        ((coeff_bounds K n).1.trans (coeff_majorant K n))
    _ ≤ d * ((Real.log 4 + 4) * x^2) * (2/x^2) := by
      rw [← sum_mul, ← mul_sum]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hd
      have he : Icc 1 ⌊x^2⌋₊ = Ioc 0 ⌊x^2⌋₊ := by ext; simp; omega
      rw [he]
      exact Chebyshev.psi_le_const_mul_self hy.le
    _ = _ := by
      unfold d meshCost
      have : x ≠ 0 := by linarith
      field_simp

private theorem mass_gap {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    ‖mass K y - mass K x‖ ≤ limitCost K * (y-x) := by
  rw [mass_sub K (by linarith) hxy]
  have h := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume) (a := x) (b := y))
    (fun t ht => sample_bound K (hx.trans ht.1.le))
  rwa [Real.volume_real_Ioc_of_le hxy] at h

private lemma cell_error :
    ∃ C ≥ (0 : ℝ), ∀ k : ℕ, 3 ≤ k →
      ‖mass K (↑(k+1 : ℕ)) - mass K k - ↑(primeShell K ((k : ℝ)^2))‖ ≤ C / k := by
  obtain ⟨B,hB,hb⟩ := prime_correction_bound K
  let L := (Module.finrank ℚ K : ℝ) * (2*B)
  have hL : 0 ≤ L := by unfold L; positivity
  have hm := meshCost_nonneg K
  refine ⟨L+3*meshCost K, by positivity, fun k hk => ?_⟩
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by linarith
  let P := (primeShell K ((k:ℝ)^2) : ℂ)
  have hi : IntervalIntegrable (sample K) volume (k:ℝ) ((k:ℝ)+1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (k:ℝ) ≤ k+1)).mpr
      (sample_integrable K hk₀)
  have he : ∫ _ in (k:ℝ)..(k:ℝ)+1, P = P := by simp
  rw [Nat.cast_add, Nat.cast_one, mass_sub K (by linarith) (by linarith),
    ← intervalIntegral.integral_of_le (by linarith : (k:ℝ) ≤ k+1)]
  change ‖_ - P‖ ≤ _
  rw [← he, ← intervalIntegral.integral_sub hi intervalIntegrable_const]
  have local_bound : ∀ x ∈ Set.uIoc (k:ℝ) ((k:ℝ)+1), ‖sample K x - P‖ ≤
      (L+3*meshCost K)/k := by
    rw [Set.uIoc_of_le (by linarith : (k:ℝ) ≤ k+1)]
    intro x hx
    obtain ⟨h₁,h₂⟩ := hx
    have hx₀ := hk₀.trans h₁
    have hx4 : 4 < x^2 := by nlinarith
    have hkg : (k:ℝ)^2 ≤ x^2 := by nlinarith
    unfold sample P
    rw [test_eq K hx4, ← ofReal_sub, norm_real, Real.norm_eq_abs, add_div]
    refine (abs_sub_le _ (primeShell K (x^2)) _).trans (add_le_add ?_ ?_)
    · refine (hb (x^2) (by positivity)).trans ?_
      rw [show (1/2:ℝ)-1 = -(1/2) by ring, Real.rpow_neg (sq_nonneg _),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hx₀.le]
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ hk₀ h₁.le) hL).trans_eq (div_eq_mul_inv L k).symm
    · rw [abs_sub_comm]
      refine (prime_gap K (by positivity) hkg).trans ?_
      have ht : x^2 - (k:ℝ)^2 ≤ 3*k := by nlinarith
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hm) (sq_nonneg _)).trans_eq ?_
      field_simp
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const local_bound

/-- Error over the full block is bounded independently of its starting index. -/
private theorem block_error :
    ∃ C ≥ (0 : ℝ), ∀ m : ℕ, 3 ≤ m →
      ‖mass K (↑(2*m : ℕ)) - mass K m -
        ↑(∑ k ∈ Ico m (2*m), primeShell K ((k:ℝ)^2))‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := cell_error K
  refine ⟨C,hC,fun m hm => ?_⟩
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [← sum_Ico_sub (fun k => mass K k) (by omega : m ≤ 2*m), ofReal_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => C / (m:ℝ)) ?_).trans_eq ?_)
  · intro k hk
    have he := (mem_Ico.mp hk).1
    exact (h k (hm.trans he)).trans (div_le_div_of_nonneg_left hC hm₀ (by exact_mod_cast he))
  · rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*m-m=m by omega]
    field_simp

/-- Each starting index is allowed, and only one signed sum is tested per index. -/
def signedBlock (m : ℕ) : ℝ := ∑ k ∈ Ico m (2*m), primeShell K ((k:ℝ)^2)

private lemma mass_of_blocks {a B : ℝ} (ha : 0 < a) (_hB : 0 ≤ B)
    (h : ∀ᶠ m : ℕ in atTop, |signedBlock K m| ≤ B * (m:ℝ)^a) :
    mass K =O[atTop] (· ^ a : ℝ → ℝ) := by
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 3))
  obtain ⟨C,hC,hc⟩ := block_error K
  have h₃ := (hm₀ m₀ le_rfl).2
  have hc₀ := cost_nonneg K
  have hp : 0 < (2:ℝ)^a - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha)
  let T := B + C + limitCost K
  let D := max (T/((2:ℝ)^a-1)) (∑ k ∈ range (2*m₀), ‖mass K k‖)
  have hD : 0 ≤ D := le_trans (sum_nonneg fun _ _ => norm_nonneg _) (le_max_right _ _)
  have hd : T ≤ D * ((2:ℝ)^a-1) := (div_le_iff₀ hp).mp (le_max_left _ _)
  have hrec (n : ℕ) (hn : m₀ ≤ n) : ‖mass K n‖ ≤ D * (n:ℝ)^a := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      by_cases hsmall : n < 2*m₀
      · have h₀ : ‖mass K n‖ ≤ D := le_trans
          (single_le_sum (f := fun k : ℕ => ‖mass K k‖) (fun _ _ => norm_nonneg _)
            (mem_range.mpr hsmall)) (le_max_right _ _)
        exact h₀.trans (le_mul_of_one_le_right hD (Real.one_le_rpow hn' ha.le))
      let m := n / 2
      have hm : m₀ ≤ m := by unfold m; omega
      have hmn : m < n := by unfold m; omega
      have hmn' : 2*m ≤ n := by unfold m; omega
      have hm' : n ≤ 2*m+1 := by unfold m; omega
      have h₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hpow := Real.one_le_rpow h₁ ha.le
      have hg : ‖mass K n - mass K (↑(2*m : ℕ))‖ ≤ limitCost K := by
        refine (mass_gap K (by exact_mod_cast (show 3 ≤ 2*m by omega))
          (by exact_mod_cast hmn')).trans (mul_le_of_le_one_right hc₀ ?_)
        have : (n:ℝ) ≤ ↑(2*m:ℕ) + (1:ℝ) := by exact_mod_cast hm'
        linarith
      have hj : ‖mass K (↑(2*m : ℕ)) - mass K m‖ ≤ C + B * (m:ℝ)^a := by
        refine (norm_le_norm_sub_add _ (signedBlock K m : ℂ)).trans
          (add_le_add (hc m (hm₀ m hm).2) ?_)
        rw [norm_real, Real.norm_eq_abs]
        exact (hm₀ m hm).1
      calc
        _ ≤ limitCost K + (C + B*(m:ℝ)^a + D*(m:ℝ)^a) :=
          (norm_le_norm_sub_add _ (mass K (↑(2*m : ℕ)))).trans
            (add_le_add hg ((norm_le_norm_sub_add _ (mass K m)).trans
              (add_le_add hj (ih m hmn hm))))
        _ ≤ T*(m:ℝ)^a + D*(m:ℝ)^a := by
          unfold T
          nlinarith
        _ ≤ D*((2:ℝ)^a-1)*(m:ℝ)^a + D*(m:ℝ)^a :=
          add_le_add_left (mul_le_mul_of_nonneg_right hd (by positivity)) _
        _ = D*(↑(2*m : ℕ) : ℝ)^a := by
          push_cast
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          ring
        _ ≤ D*(n:ℝ)^a := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmn') ha.le) hD
  refine isBigO_iff.mpr ⟨limitCost K + D, ?_⟩
  filter_upwards [eventually_ge_atTop (m₀:ℝ)] with x hx
  have hx₀ : (1:ℝ) ≤ x := (show (1:ℝ) ≤ m₀ by exact_mod_cast (show 1 ≤ m₀ by omega)).trans hx
  have hf := Nat.floor_le (zero_le_one.trans hx₀)
  have hm := Nat.le_floor hx
  have hgap : ‖mass K x - mass K ⌊x⌋₊‖ ≤ limitCost K := by
    refine (mass_gap K (by exact_mod_cast h₃.trans hm) hf).trans
      (mul_le_of_le_one_right hc₀ ?_)
    linarith [Nat.lt_floor_add_one x]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx₀) _), add_mul]
  refine (norm_le_norm_sub_add _ (mass K ⌊x⌋₊)).trans (add_le_add
    (hgap.trans (le_mul_of_one_le_right hc₀ (Real.one_le_rpow hx₀ ha.le))) ?_)
  exact (hrec _ hm).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hf ha.le) hD)

theorem zero_forces_signed_block_excess {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : (1+a)/2 < w.re) (h₁ : w.re < 1)
    (hz : Z w = 0) {B : ℝ} (hB : 0 ≤ B) :
    ∃ᶠ m : ℕ in atTop, B * (m:ℝ)^a < |signedBlock K m| := by
  intro h
  have ht := mass_of_blocks K ha hB (h.mono fun _ hh => le_of_not_gt hh)
  exact zero_free_of_mass K hZ ht hw (by linarith) h₁ hz

/-- A signed sum over the complete block [m,2m) suffices for every late m. -/
theorem rh_of_signed_blocks
    (h : ∀ a : ℝ, 0 < a → ∃ B ≥ (0 : ℝ), ∀ᶠ m : ℕ in atTop,
      |signedBlock K m| ≤ B * (m:ℝ)^a) : DedekindZetaRH K := by
  obtain ⟨Z,hZ,hreflect⟩ := exists_dedekind_continuation_with_reflection K
  have hr (w : ℂ) (hlo : 1/2 < w.re) (hhi : w.re < 1) (hz : Z w = 0) : False := by
    let a := w.re - 1/2
    have ha : 0 < a := sub_pos.mpr hlo
    obtain ⟨B,hB,hb⟩ := h a ha
    exact zero_free_of_mass K hZ (mass_of_blocks K ha hB hb) (by unfold a; linarith)
      (by linarith) hhi hz
  apply (dedekindZetaRH_iff_strip hZ).2
  intro w hlo hhi hz
  refine le_antisymm (le_of_not_gt (fun h => hr w h hhi hz)) ?_
  by_contra! hw
  exact hr (1 - conj w) (by simp; linarith) (by simp; linarith) (hreflect w hlo hhi hz)

theorem rh_of_absolute_blocks
    (h : ∀ a : ℝ, 0 < a → ∃ B ≥ (0 : ℝ), ∀ᶠ m : ℕ in atTop,
      (∑ k ∈ Ico m (2*m), |primeShell K ((k:ℝ)^2)|) ≤ B * (m:ℝ)^a) :
    DedekindZetaRH K := by
  apply rh_of_signed_blocks K
  intro a ha
  obtain ⟨B,hB,hb⟩ := h a ha
  exact ⟨B,hB,hb.mono fun _ hh => (abs_sum_le_sum_abs _ _).trans hh⟩

#print axioms block_error
#print axioms mass_of_blocks
#print axioms zero_forces_signed_block_excess
#print axioms rh_of_signed_blocks
#print axioms rh_of_absolute_blocks

/-! ## Starting the signed blocks only at squares -/

private def reading (k : ℕ) := primeShell K ((k:ℝ)^2)

private lemma reading_gap {m x y : ℕ} (hm : 1 ≤ m) (hmx : m ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 4*x) :
    |reading K y - reading K x| ≤ 5 * meshCost K * ((y:ℝ)-x) / m := by
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have hx : (m:ℝ) ≤ x := by exact_mod_cast hmx
  have hx₀ := hm₀.trans_le hx
  have hyx : (x:ℝ) ≤ y := by exact_mod_cast hxy
  have hy' : (y:ℝ) ≤ 4*x := by exact_mod_cast hy
  have hc := meshCost_nonneg K
  have h₀ := sub_nonneg.mpr hyx
  unfold reading
  rw [abs_sub_comm]
  refine (prime_gap K (by positivity) (pow_le_pow_left₀ hx₀.le hyx 2)).trans ?_
  have h : (y:ℝ)^2 - (x:ℝ)^2 ≤ 5*((y:ℝ)-x)*x := by nlinarith
  calc
    _ ≤ meshCost K * (5*((y:ℝ)-x)*x) / (x:ℝ)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hc) (sq_nonneg _)
    _ = 5 * meshCost K * ((y:ℝ)-x) / x := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hm₀ hx

private def slope (m : ℕ) := signedBlock K (m+1) - signedBlock K m

private lemma slope_eq (m : ℕ) :
    slope K m = reading K (2*m) + reading K (2*m+1) - reading K m := by
  unfold slope signedBlock reading
  rw [sum_Ico_eq_sub _ (by omega : m+1 ≤ 2*(m+1)),
    sum_Ico_eq_sub _ (by omega : m ≤ 2*m), show 2*(m+1)=2*m+1+1 by omega,
    sum_range_succ, sum_range_succ, sum_range_succ]
  ring

private lemma slope_gap {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hn : n ≤ 4*m) :
    |slope K n - slope K m| ≤ 25 * meshCost K * ((n:ℝ)-m)/m := by
  have h₁ := abs_le.mp (reading_gap K hm (by omega : m ≤ 2*m)
    (by omega : 2*m ≤ 2*n) (by omega))
  have h₂ := abs_le.mp (reading_gap K hm (by omega : m ≤ 2*m+1)
    (by omega : 2*m+1 ≤ 2*n+1) (by omega))
  have h₃ := abs_le.mp (reading_gap K hm le_rfl hmn hn)
  push_cast at h₁ h₂
  rw [slope_eq, slope_eq, abs_le]
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

private lemma linear_error {j n : ℕ} (hj : 1 ≤ j) (hjn : j^2 ≤ n) (hn : n ≤ (j+1)^2) :
    |signedBlock K n - signedBlock K (j^2) -
      ((n:ℝ)-(j:ℝ)^2)*slope K (j^2)| ≤ 225 * meshCost K := by
  have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  have hm : 1 ≤ j^2 := by nlinarith
  have he : n ≤ 4*j^2 := by nlinarith
  have hh : (n:ℝ)-(j:ℝ)^2 ≤ 3*j := by
    have h : n ≤ j^2 + 3*j := by nlinarith
    have : (n:ℝ) ≤ (j:ℝ)^2 + 3*j := by exact_mod_cast h
    linarith
  have hc := meshCost_nonneg K
  let C := 25 * meshCost K * (3*j) / (j:ℝ)^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hs : ∑ k ∈ Ico (j^2) n, slope K k = signedBlock K n - signedBlock K (j^2) :=
    sum_Ico_sub (signedBlock K) hjn
  have ht : ∑ _k ∈ Ico (j^2) n, slope K (j^2) = ((n:ℝ)-(j:ℝ)^2)*slope K (j^2) := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hjn, Nat.cast_pow]
  rw [← hs, ← ht, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => C) ?_).trans ?_)
  · intro k hk
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
    refine (slope_gap K hm h₁ (h₂.le.trans he)).trans ?_
    unfold C
    rw [Nat.cast_pow]
    have : (k:ℝ) ≤ n := by exact_mod_cast h₂.le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
      (by positivity)) (by positivity)
  · rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hjn, Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_right hh hC).trans_eq ?_
    unfold C
    field_simp
    ring

theorem block_interpolation {j n : ℕ} (hj : 1 ≤ j) (hjn : j^2 ≤ n) (hn : n ≤ (j+1)^2) :
    |signedBlock K n| ≤
      2*|signedBlock K (j^2)| + |signedBlock K ((j+1)^2)| + 450 * meshCost K := by
  have h₁ := linear_error K hj hjn hn
  have h₂ := linear_error K hj (hjn.trans hn) le_rfl
  have h₃ : |((n:ℝ)-(j:ℝ)^2)*slope K (j^2)| ≤
      |((↑((j+1)^2:ℕ):ℝ)-(j:ℝ)^2)*slope K (j^2)| := by
    have h₄ : (j:ℝ)^2 ≤ n := by exact_mod_cast hjn
    have h₅ : (n:ℝ) ≤ ↑((j+1)^2:ℕ) := by exact_mod_cast hn
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₄),
      abs_of_nonneg (sub_nonneg.mpr (h₄.trans h₅))]
    exact mul_le_mul_of_nonneg_right (sub_le_sub h₅ le_rfl) (abs_nonneg _)
  have h₄ := abs_le.mp h₁
  have h₅ := abs_le.mp h₂
  have h₆ := abs_le.mp (le_refl |signedBlock K (j^2)|)
  have h₇ := abs_le.mp (le_refl |signedBlock K ((j+1)^2)|)
  have h₈ := abs_le.mp h₃
  rw [abs_le]
  rcases le_total 0 (((↑((j+1)^2:ℕ):ℝ)-(j:ℝ)^2)*slope K (j^2)) with ha|ha
  · rw [abs_of_nonneg ha] at h₈
    constructor <;> linarith
  · rw [abs_of_nonpos ha] at h₈
    constructor <;> linarith

private theorem of_square_blocks {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (h : ∀ᶠ j : ℕ in atTop, |signedBlock K (j^2)| ≤ B * ((j:ℝ)^2)^a) :
    ∃ C ≥ (0:ℝ), ∀ᶠ m : ℕ in atTop, |signedBlock K m| ≤ C * (m:ℝ)^a := by
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  have hc := meshCost_nonneg K
  refine ⟨2*B+B*(4:ℝ)^a+450*meshCost K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (j₀^2)] with m hm
  let j := Nat.sqrt m
  have hj : j₀ ≤ j := Nat.le_sqrt'.mpr hm
  have hj₁ := (hj₀ j hj).2
  have h₁ : j^2 ≤ m := Nat.sqrt_le' m
  have h₂ : m ≤ (j+1)^2 := (Nat.lt_succ_sqrt' m).le
  have h₃ : (j+1)^2 ≤ 4*m := by nlinarith
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by nlinarith)
  refine (block_interpolation K hj₁ h₁ h₂).trans ?_
  rw [add_mul, add_mul, mul_assoc, mul_assoc B, ← Real.mul_rpow (by norm_num) (by positivity)]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_) ?_
  · exact (hj₀ j hj).1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sq_nonneg _) (by exact_mod_cast h₁) ha.le) hB)
  · exact (hj₀ (j+1) (by omega)).1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sq_nonneg _) (by exact_mod_cast h₃) ha.le) hB)
  · exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hm₁ ha.le)

/-- Only the signed sum over j² ≤ k < 2j² enters the arithmetic hypothesis. -/
theorem rh_of_sparse_signed_blocks
    (h : ∀ a : ℝ, 0 < a → ∃ B ≥ (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      |signedBlock K (j^2)| ≤ B * ((j:ℝ)^2)^a) : DedekindZetaRH K := by
  apply rh_of_signed_blocks K
  intro a ha
  obtain ⟨B,hB,hb⟩ := h a ha
  exact of_square_blocks K ha hB hb

theorem zero_forces_sparse_signed_excess {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : (1+a)/2 < w.re) (h₁ : w.re < 1)
    (hz : Z w = 0) {B : ℝ} (hB : 0 ≤ B) :
    ∃ᶠ j : ℕ in atTop, B * ((j:ℝ)^2)^a < |signedBlock K (j^2)| := by
  intro h
  obtain ⟨C,hC,hc⟩ := of_square_blocks K ha hB (h.mono fun _ hh => le_of_not_gt hh)
  exact zero_forces_signed_block_excess K hZ ha hw h₁ hz hC (hc.mono fun _ h => not_lt.mpr h)

#print axioms block_interpolation
#print axioms rh_of_sparse_signed_blocks
#print axioms zero_forces_sparse_signed_excess


open private prime_extend from AbelSquareMesh

/-- A single nonnegative weight for each prime in the whole block. -/
def blockWeight (m p : ℕ) : ℝ :=
  ∑ k ∈ Ico m (2*m), closedTent ((k:ℝ)^2) p

theorem blockWeight_nonneg (m p : ℕ) : 0 ≤ blockWeight m p :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem block_as_prime_sum {m : ℕ} (hm : 1 ≤ m) :
    signedBlock K m =
      (∑ p ∈ Icc 1 ((2*m)^2) with p.Prime, numberFieldMangoldt K p * blockWeight m p) -
      (m:ℝ) * (Real.log 2 / 2) := by
  have he (k : ℕ) (hk : k ∈ Ico m (2*m)) :
      primeShell K ((k:ℝ)^2) =
        (∑ p ∈ Icc 1 ((2*m)^2) with p.Prime,
          numberFieldMangoldt K p * closedTent ((k:ℝ)^2) p) - Real.log 2 / 2 := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
    have h₀ : 0 < k := hm.trans h₁
    have hy : (k:ℝ)^2 ≤ (↑((2*m)^2:ℕ):ℝ) := by exact_mod_cast pow_le_pow_left₀ (Nat.zero_le k) h₂.le 2
    rw [prime_extend K (by positivity) hy, Nat.floor_natCast]
  unfold signedBlock
  rw [sum_congr rfl he, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ico,
    show 2*m-m=m by omega, sum_comm]
  simp only [blockWeight, mul_sum]

#print axioms block_as_prime_sum
#print axioms blockWeight_nonneg

end FieldTarget.Abel
