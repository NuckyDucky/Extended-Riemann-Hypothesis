import Batteries.Tactic.OpenPrivate
import RationalShortPerron

/-! A strip version of the project's RationalShortPerron.lean. The original
kernel, pole subtraction, remainder estimates and strict cutoff identity
are unchanged. Analyticity and growth are only needed to the right of β. -/
namespace GreenGrid.Contour
open SuperZetaResearch SuperZetaResearch.RationalShortPerron
open AlpogeSuperZeta MellinDirichletKernel ArithmeticFunction Complex Filter Finset MeasureTheory Set
open scoped Classical Topology

noncomputable section
open private M reference reference_hasMellin principalNumerator remainder residualMellin
  principalNumerator_one remainder_analytic remainder_strip_bound remainder_height_bound
  from RationalShortPerron

/-- Inputs for a Dirichlet series with unit residue at one. -/
structure Data (β : ℝ) (coeff : ArithmeticFunction ℂ) (regular : ℂ → ℂ) : Prop where
  floor : 1/2 ≤ β
  summable : ∀ ⦃z : ℂ⦄, 1 < z.re → LSeriesSummable coeff z
  series_eq : ∀ ⦃z : ℂ⦄, 1 < z.re → LSeries coeff z = regular z + 1 / (z - 1)
  analytic : ∀ ⦃z : ℂ⦄, β < z.re → AnalyticAt ℂ regular z
  logBound : ∀ ⦃a : ℝ⦄, β < a → a ≤ 1 →
    ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ 3 / 2 →
      ‖regular z‖ ≤ C * (1 + Real.log (1 + |z.im|))

variable {coeff : ArithmeticFunction ℂ} {R : ℂ → ℂ}
variable {β : ℝ}

private theorem residualMellin_analytic (hData : Data β coeff R)
    {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : β < z.re) :
    AnalyticAt ℂ (residualMellin R d) z :=
  ((shortPerronMultiplier_analytic d hd (by linarith [hData.floor])).mul
    (hData.analytic hz)).add
    (remainder_analytic hd (by linarith [hData.floor]))

private theorem residual_hasMellin (hData : Data β coeff R) {d : ℝ} (hd : 0 < d)
    {z : ℂ} (hz : 1 < z.re) :
    HasMellin (fun v => sharpPerron coeff d v - M d 1 * reference v)
      z (residualMellin R d z) := by
  have hR : HasMellin (sharpPerron coeff d) z
      (M d z * LSeries coeff z) :=
    dirichletKernelSum_hasMellin coeff
      (shortPerronKernel_hasMellin hd (one_pos.trans hz))
      (hData.summable (by simpa using hz))
  have hE := reference_hasMellin hz
  have he := hasMellin_const_smul hE.1 (M d 1)
  have hf := hasMellin_sub hR.1 he.1
  refine ⟨hf.1, ?_⟩
  rw [show (fun v => sharpPerron coeff d v - M d 1 * reference v) =
      (fun v => sharpPerron coeff d v - M d 1 • reference v) from rfl,
    hf.2, he.2, hR.2, hE.2]
  have hz₁ : z ≠ 1 := by rintro rfl; norm_num at hz
  rw [hData.series_eq hz, residualMellin, remainder, dslope_of_ne _ hz₁,
    slope_def_field, principalNumerator_one, sub_zero, principalNumerator]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem logarithmic_part_bound (hData : Data β coeff R) {a e : ℝ}
    (ha : β < a) (ha₁ : a ≤ 1) (he : 0 < e) (he₁ : e ≤ 1) :
    ∃ C ≥ 0, ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ z : ℂ, a ≤ z.re → z.re ≤ 3 / 2 →
      ‖M d z * R z‖ ≤ C * d ^ (-e) / (1 + |z.im|) ^ (1 + e / 2) := by
  obtain ⟨A, hA, hS⟩ := hData.logBound ha ha₁
  let B := A * (1 + (e / 2)⁻¹)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨81 * B, by positivity, fun d hd hd₁ z hl hr => ?_⟩
  let U := 1 + |z.im|
  have hU₁ : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg z.im]
  have hU : 0 < U := one_pos.trans_le hU₁
  have hS' : ‖R z‖ ≤ B * U ^ (e / 2) := by
    calc
      _ ≤ A * (1 + Real.log U) := hS z hl hr
      _ ≤ A * ((1 + (e / 2)⁻¹) * U ^ (e / 2)) :=
        mul_le_mul_of_nonneg_left (one_add_log_le_power hU₁ (by linarith)) hA.le
      _ = _ := by dsimp [B]; ring
  rw [norm_mul]
  calc
    _ ≤ ((81 * d ^ (-e)) / U ^ (1 + e)) * (B * U ^ (e / 2)) :=
      mul_le_mul (shortPerronMultiplier_norm_le hd hd₁ he he₁ (hData.floor.trans (ha.le.trans hl)) hr)
        hS' (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show (1 + e : ℝ) = (1 + e / 2) + e / 2 by ring, Real.rpow_add hU]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hU (e / 2)),
        ne_of_gt (Real.rpow_pos_of_pos hU (1 + e / 2))]
      ring

private theorem residual_continuousAt (hData : Data β coeff R) {d v : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 < v) :
    ContinuousAt (fun u => sharpPerron coeff d u - M d 1 * reference u) v := by
  have hS : ContinuousAt (sharpPerron coeff d) v :=
    dirichletKernelSum_continuousAt_of_power (s := 2) (by norm_num) (by norm_num) hv
      (shortPerronKernel_continuous d).continuousOn (shortPerronKernel_norm_le_power hd hd₁)
      (hData.summable (by norm_num))
  have hcp : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ)) v :=
    (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hv)).comp continuous_ofReal.continuousAt
  have hT : Continuous (perronTent 1) := by unfold perronTent; fun_prop
  exact hS.sub (continuousAt_const.mul (hcp.mul hT.continuousAt))

theorem sharpPerron_main_term (hData : Data β coeff R) {a e : ℝ}
    (ha : β < a) (ha₁ : a < 1) (he : 0 < e) (he₁ : e ≤ 1) :
    ∃ A ≥ 0, ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ v > (0 : ℝ),
      ‖sharpPerron coeff d v - M d 1 * reference v‖ ≤ A * d ^ (-e) * v ^ (-a) := by
  have hβ := hData.floor
  obtain ⟨C, hC, hB⟩ := logarithmic_part_bound hData ha ha₁.le he he₁
  let r := 1 + e / 2
  have hr : 1 < r := by dsimp [r]; linarith
  let B := 1 + (1 - a)⁻¹
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  let J := ∫ t : ℝ, ((1 + |t|) ^ r)⁻¹
  have hJ : 0 ≤ J := integral_nonneg fun t => by positivity
  let A := (1 / (2 * Real.pi)) * ((C + 18 * B) * J)
  refine ⟨A, by dsimp [A]; positivity, fun d hd hd₁ v hv => ?_⟩
  obtain ⟨D, hD, hRem⟩ := remainder_strip_bound (hData.floor.trans_lt ha) hd hd₁
  let b : ℝ := 3 / 2
  have hab : a ≤ b := by dsimp [b]; linarith
  have hA (z : ℂ) (hl : a ≤ z.re) (_ : z.re ≤ b) : DifferentiableAt ℂ (residualMellin R d) z :=
    (residualMellin_analytic hData hd (ha.trans_le hl)).differentiableAt
  have hWeaken (z : ℂ) (L : ℝ) (hL : 0 ≤ L) :
      L / (1 + |z.im|) ^ 2 ≤ L * d ^ (-e) / (1 + |z.im|) ^ r := by
    let U := 1 + |z.im|
    have hU₁ : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg z.im]
    have hU : 0 < U := one_pos.trans_le hU₁
    have hd' : 1 ≤ d ^ (-e) := by
      rw [← Real.rpow_zero d]
      exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith)
    have hP : U ^ r ≤ U ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hU₁ (by dsimp [r]; linarith)
    calc
      _ ≤ L / U ^ r := div_le_div_of_nonneg_left hL (Real.rpow_pos_of_pos hU r) hP
      _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right hL hd') (by positivity)
  have hDecay (z : ℂ) (hl : a ≤ z.re) (hu : z.re ≤ b) :
      ‖residualMellin R d z‖ ≤ ((C + D) * d ^ (-e)) / (1 + |z.im|) ^ r := by
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (hB d hd hd₁ z hl hu)
      ((hRem z hl hu).trans (hWeaken z D hD))).trans_eq (by rw [← add_div, ← add_mul])
  have hI := verticalIntegrable_of_power_decay hr le_rfl hab hA hDecay
  have hRight := verticalIntegrable_of_power_decay hr hab le_rfl hA hDecay
  let f := fun u => sharpPerron coeff d u - M d 1 * reference u
  have hconv : MellinConvergent f (b : ℂ) := (residual_hasMellin hData hd (by norm_num [b])).1
  have hEq (t : ℝ) : mellin f ((b : ℂ) + (t : ℂ) * I) =
      residualMellin R d ((b : ℂ) + (t : ℂ) * I) :=
    (residual_hasMellin hData hd (by norm_num [b, mul_re])).2
  have hInt : VerticalIntegrable (mellin f) b := hRight.congr (Eventually.of_forall fun t => (hEq t).symm)
  change ‖f v‖ ≤ _
  rw [← mellinInv_mellin_eq _ _ hv hconv hInt (residual_continuousAt hData hd hd₁ hv),
    show mellinInv b (mellin f) v = mellinInv b (residualMellin R d) v by simp only [mellinInv, hEq],
    ← mellinInv_eq_of_power_decay hr hv hab hA hDecay]
  have hLine (t : ℝ) :
      ‖residualMellin R d ((a : ℂ) + (t : ℂ) * I)‖ ≤
        ((C + 18 * B) * d ^ (-e)) * ((1 + |t|) ^ r)⁻¹ := by
    let z := (a : ℂ) + (t : ℂ) * I
    have hz : z.re = a := by simp [z, mul_re]
    have hi : z.im = t := by simp [z, mul_im]
    have hR : z.re ≤ 3 / 2 := by rw [hz]; linarith
    have hI := abs_im_le_norm (z - 1)
    rw [sub_im, one_im, sub_zero] at hI
    have hRe : 1 - a ≤ ‖z - 1‖ := by
      have h := abs_re_le_norm (z - 1)
      rw [sub_re, one_re, hz, abs_of_neg (by linarith : a - 1 < 0)] at h
      linarith
    have hUI : 1 ≤ (1 - a)⁻¹ * ‖z - 1‖ := by
      rw [← div_eq_inv_mul]
      exact (one_le_div (by linarith : 0 < 1 - a)).mpr hRe
    have hDist : 1 + |z.im| ≤ B * ‖z - 1‖ := by dsimp [B]; rw [add_mul, one_mul]; linarith
    change ‖residualMellin R d z‖ ≤ _
    have h := (norm_add_le _ _).trans
      (add_le_add (hB d hd hd₁ z hz.ge hR)
        ((remainder_height_bound hd hd₁ (by rw [hz]; linarith) hR hDist).trans
          (hWeaken z (18 * B) (by positivity))))
    rw [← add_div, ← add_mul, hi, div_eq_mul_inv] at h
    exact h
  have hDom := (integrable_inverse_add_abs_rpow hr).const_mul ((C + 18 * B) * d ^ (-e))
  have hJ' := integral_mono hI.norm hDom hLine
  rw [integral_const_mul] at hJ'
  calc
    _ ≤ ((1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖residualMellin R d ((a : ℂ) + (t : ℂ) * I)‖) * v ^ (-a) :=
      norm_mellinInv_le hv hI
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ' (by positivity))
        (Real.rpow_nonneg hv.le _)).trans_eq ?_
      dsimp only [A, J]
      ring

theorem sharpPerron_scaled (hData : Data β coeff R) {a e : ℝ}
    (ha : β < a) (ha₁ : a < 1) (he : 0 < e) (he₁ : e ≤ 1) :
    ∃ C ≥ 0, ∀ y ≥ (1 : ℝ),
      ‖sharpPerron coeff (1 / (2 * y)) y⁻¹ - (y : ℂ)‖ ≤ C * y ^ (a + e) := by
  have hβ := hData.floor
  obtain ⟨A, hA, hE⟩ := sharpPerron_main_term hData ha ha₁ he he₁
  refine ⟨A * (2 : ℝ) ^ e + 1, by positivity, fun y hy => ?_⟩
  have hy₀ := one_pos.trans_le hy
  let d := 1 / (2 * y)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : d ≤ 1 := (div_le_one (by positivity : 0 < 2 * y)).mpr (by linarith)
  have hv : 0 < y⁻¹ := inv_pos.mpr hy₀
  have hM := hE d hd hd₁ y⁻¹ hv
  have hRef : reference y⁻¹ = ((y - 1 : ℝ) : ℂ) := by
    have h : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
    rw [reference, perronTent, max_eq_left (sub_nonneg.mpr h), cpow_neg_one, ofReal_inv,
      inv_inv, smul_eq_mul, ← ofReal_mul]
    suffices y * (1 - y⁻¹) = y - 1 by exact_mod_cast this
    rw [mul_sub, mul_one, mul_inv_cancel₀ hy₀.ne']
  have hE' : ‖M d 1 * reference y⁻¹ - (y : ℂ)‖ ≤ 1 := by
    change ‖shortPerronMultiplier d 1 * reference y⁻¹ - (y : ℂ)‖ ≤ 1
    rw [shortPerronMultiplier_one hd, hRef, ← ofReal_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    rw [abs_le]
    have hD : d * y = 1 / 2 := by dsimp [d]; field_simp
    constructor <;> nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hy)]
  have hdPow : d ^ (-e) = (2 : ℝ) ^ e * y ^ e := by
    dsimp [d]
    rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.mul_rpow (by norm_num) hy₀.le]
  rw [Real.inv_rpow hy₀.le, Real.rpow_neg hy₀.le, inv_inv, hdPow] at hM
  calc
    _ ≤ ‖sharpPerron coeff d y⁻¹ - M d 1 * reference y⁻¹‖ +
        ‖M d 1 * reference y⁻¹ - (y : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ A * ((2 : ℝ) ^ e * y ^ e) * y ^ a + 1 := add_le_add hM hE'
    _ ≤ _ := by
      rw [Real.rpow_add hy₀, add_mul, one_mul]
      have h := Real.one_le_rpow hy (show 0 ≤ a + e by linarith)
      rw [Real.rpow_add hy₀] at h
      nlinarith only [h]

theorem strictPrefix_main_term (hData : Data β coeff R)
    {t : ℝ} (ht : β < t) (ht₁ : t < 1) :
    ∃ C ≥ 0, ∀ x ≥ (2 : ℝ),
      ‖rationalStrictPrefix coeff x - (x : ℂ)‖ ≤ C * x ^ t := by
  have hβ := hData.floor
  let r := (β + t) / 2
  let e := t - r
  have hr : β < r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have he : 0 < e := by dsimp [r, e]; linarith
  have he₁ : e ≤ 1 := by dsimp [r, e]; linarith
  obtain ⟨C, hC, hB⟩ := sharpPerron_scaled hData hr hr₁ he he₁
  refine ⟨C + 1, by positivity, fun x hx => ?_⟩
  let y : ℝ := (⌈x⌉₊ : ℝ) - 1
  have hy : 1 ≤ y := by dsimp [y]; linarith [Nat.le_ceil x]
  have hL : x - 1 ≤ y := by dsimp [y]; linarith [Nat.le_ceil x]
  have hR : y ≤ x := by dsimp [y]; linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  have hE := hB y hy
  rw [show r + e = t by dsimp [e]; ring] at hE
  change ‖dirichletKernelSum coeff (shortPerronKernel (1 / (2 * y))) y⁻¹ -
    (y : ℂ)‖ ≤ C * y ^ t at hE
  rw [perron_eq_rationalStrictPrefix coeff hx] at hE
  have hClose : ‖(y : ℂ) - (x : ℂ)‖ ≤ 1 := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc
    _ ≤ ‖rationalStrictPrefix coeff x - (y : ℂ)‖ +
        ‖(y : ℂ) - (x : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ C * y ^ t + 1 := add_le_add hE hClose
    _ ≤ C * x ^ t + x ^ t := add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) hR (by linarith)) hC)
      (Real.one_le_rpow (by linarith) (by linarith))
    _ = _ := by ring


#print axioms sharpPerron_main_term
#print axioms sharpPerron_scaled
#print axioms strictPrefix_main_term
end
end GreenGrid.Contour
