import MellinAnalytic
import MellinFourier

namespace CylinderBand.Mellin

open MeasureTheory Set Filter Complex
open scoped FourierTransform Topology ComplexConjugate InnerProductSpace

noncomputable section

theorem norm_sq_Lp_eq_integral {K : Type*} [RCLike K] (f : Lp K 2 (volume : Measure ℝ)) :
    ‖f‖^2 = ∫ u : ℝ, ‖f u‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := K) f
  rw [L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at h
  exact RCLike.ofReal_injective h.symm

theorem pairing_eq_inner {f g : ℝ → ℂ} {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : (u : ℝ → ℂ) =ᵐ[volume] f) (hv : (v : ℝ → ℂ) =ᵐ[volume] g) :
    (∫ t : ℝ, f t * conj (g t)) = ⟪v,u⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with t ht ht'
  rw [ht, ht', RCLike.inner_apply]

theorem norm_sq_Lp_of_memLp {K : Type*} [RCLike K] {f : ℝ → K} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ u : ℝ, ‖f u‖^2 := by
  rw [norm_sq_Lp_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with u hu
  rw [hu]

theorem indicator_pairing {b : ℝ} (f g : ℝ → ℂ) :
    (∫ u : ℝ, f u * conj ((Icc 0 b).indicator g u)) =
      ∫ u in Icc 0 b, f u * conj (g u) := by
  rw [← integral_indicator measurableSet_Icc]
  congr 1
  funext u
  by_cases hu : u ∈ Icc 0 b <;> simp [hu]

/-- A thin-strip square-integrable vertical envelope controls all finite time energies. -/
theorem finite_energy (F : ℝ → ℂ) (G : ℂ → ℂ) (B : ℝ → ℝ) {a σ : ℝ}
    (ha : 0 < a) (haσ : a < σ) (hσ : σ ≤ 1) (hF : Measurable F)
    (hlocal : ∀ b ≥ 0, ∃ C : ℝ, ∀ u ∈ Icc 0 b, ‖F u‖ ≤ C)
    (hG : DifferentiableOn ℂ G {z : ℂ | a < z.re ∧ z.re < 3})
    (hB : MemLp B 2 volume)
    (hbound : ∀ z ∈ strip a, ∀ t : ℝ, ‖line G z t‖ ≤ B t)
    (htransform : ∀ z ∈ strip a, 1 < z.re →
      Integrable (damped F z) ∧ MemLp (damped F z) 2 volume ∧ (𝓕 (damped F z)) = line G z)
    (b : ℝ) (hb : 0 ≤ b) :
    (∫ u in Icc 0 b, Real.exp (-(2*σ)*u) * ‖F u‖^2) ≤ ∫ t : ℝ, (B t)^2 := by
  have hσmem : (σ : ℂ) ∈ strip a := by
    change a < (σ : ℂ).re ∧ (σ : ℂ).re < 3 ∧ |(σ : ℂ).im| < 1
    simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨haσ, by linarith, by norm_num⟩
  let fσ := damped F (σ : ℂ)
  let g := (Icc 0 b).indicator fσ
  obtain ⟨C, hC⟩ := hlocal b hb
  have hC₀ := (norm_nonneg (F 0)).trans (hC 0 ⟨le_rfl, hb⟩)
  have hg_meas : Measurable g := by
    apply Measurable.indicator _ measurableSet_Icc
    unfold fσ damped
    fun_prop
  have hgB (u : ℝ) (hu : u ∈ Icc 0 b) : ‖fσ u‖ ≤ C := by
    rw [norm_damped, Complex.ofReal_re]
    refine (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans
      (hC u hu)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha.le.trans haσ.le)) hu.1
  have hg₂ : MemLp g 2 volume := by
    refine (memLp_indicator_const (s := Icc (0 : ℝ) b) 2 measurableSet_Icc.nullMeasurableSet C
      (Or.inr measure_Icc_lt_top.ne)).of_le_mul (c := 1) hg_meas.aestronglyMeasurable ?_
    apply ae_of_all
    intro u
    by_cases hu : u ∈ Icc 0 b
    · simpa [g, hu, Real.norm_of_nonneg hC₀] using hgB u hu
    · simp [g, hu]
  have hgI : IntegrableOn fσ (Icc 0 b) := by
    refine (integrableOn_const measure_Icc_lt_top.ne (C := C)).mono'
      (show Measurable fσ from by unfold fσ damped; fun_prop).aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Icc).mono hgB
  let V := hg₂.toLp g
  let W := (𝓕 V : Lp ℂ 2 (volume : Measure ℝ))
  let L : ℂ → ℂ := fun z => ∫ u in Icc 0 b, damped F z u * conj (fσ u)
  let R : ℂ → ℂ := fun z => ∫ t : ℝ, line G z t * conj (W t)
  have hL : DifferentiableOn ℂ L (strip a) :=
    time_pairing_differentiable ha.le hb hF hC hgI
  have hR : DifferentiableOn ℂ R (strip a) :=
    spectral_pairing_differentiable hG hB (Lp.memLp W) hbound
  have hRinner (z : ℂ) (hz : z ∈ strip a) :
      R z = ⟪W,(line_memLp hG.continuousOn hB hz (hbound z hz)).toLp (line G z)⟫_ℂ :=
    pairing_eq_inner (MemLp.coeFn_toLp _) (EventuallyEq.rfl)
  have hinitial (z : ℂ) (hz : z ∈ strip a) (hre : 1 < z.re) : L z = R z := by
    obtain ⟨hfI, hf₂, hftrans⟩ := htransform z hz hre
    have hcompat := fourier_toLp_eq hfI hf₂ (line_memLp hG.continuousOn hB hz (hbound z hz)) hftrans
    calc
      L z = ∫ u : ℝ, damped F z u * conj (g u) := (indicator_pairing _ _).symm
      _ = ⟪V,hf₂.toLp (damped F z)⟫_ℂ := pairing_eq_inner hf₂.coeFn_toLp hg₂.coeFn_toLp
      _ = ⟪W,𝓕 (hf₂.toLp (damped F z))⟫_ℂ := (Lp.inner_fourier_eq _ _).symm
      _ = R z := by rw [hcompat, hRinner z hz]
  have h₂ : (2 : ℂ) ∈ strip a := by
    have ha₁ := haσ.trans_le hσ
    norm_num [strip]
    linarith
  have hnear₁ : ∀ᶠ z in 𝓝 (2 : ℂ), z ∈ strip a := (isOpen_strip a).mem_nhds h₂
  have hnear₂ : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
    (isOpen_Ioi.preimage Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ Complex.re ⁻¹' Set.Ioi (1 : ℝ) by norm_num)
  have hnear := hnear₁.and hnear₂
  have heq : L σ = R σ :=
    ((hL.analyticOnNhd (isOpen_strip a)).eqOn_of_preconnected_of_eventuallyEq
      (hR.analyticOnNhd (isOpen_strip a)) (convex_strip a).isPreconnected h₂
      (hnear.mono fun z hz => hinitial z hz.1 hz.2)) hσmem
  let U := (line_memLp hG.continuousOn hB hσmem (hbound _ hσmem)).toLp (line G σ)
  have hinner : ⟪V,V⟫_ℂ = ⟪W,U⟫_ℂ := by
    rw [← hRinner _ hσmem, ← heq]
    calc
      ⟪V,V⟫_ℂ = ∫ u : ℝ, g u * conj (g u) :=
        (pairing_eq_inner hg₂.coeFn_toLp hg₂.coeFn_toLp).symm
      _ = ∫ u : ℝ, fσ u * conj (g u) := by
        congr 1
        funext u
        by_cases hu : u ∈ Icc 0 b <;> simp [g, hu]
      _ = L σ := indicator_pairing fσ fσ
  have hUB : ‖U‖ ≤ ‖hB.toLp B‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(line_memLp hG.continuousOn hB hσmem (hbound _ hσmem)).coeFn_toLp,
      hB.coeFn_toLp] with t ht ht'
    change ‖U t‖ ≤ _
    rw [ht, ht', Real.norm_eq_abs]
    exact (hbound _ hσmem t).trans (le_abs_self _)
  have hnorm : ‖V‖ ≤ ‖hB.toLp B‖ := by
    have hn := norm_inner_le_norm (𝕜 := ℂ) W U
    rw [← hinner, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at hn
    change ‖V‖^2 ≤ ‖𝓕 V‖ * ‖U‖ at hn
    rw [Lp.norm_fourier_eq] at hn
    by_cases he : ‖V‖ = 0
    · rw [he]; exact norm_nonneg _
    · exact (le_of_mul_le_mul_left (by simpa only [pow_two] using hn)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he))).trans hUB
  have hnormSq := pow_le_pow_left₀ (norm_nonneg V) hnorm 2
  change ‖hg₂.toLp g‖^2 ≤ ‖hB.toLp B‖^2 at hnormSq
  rw [norm_sq_Lp_of_memLp hg₂, norm_sq_Lp_of_memLp hB] at hnormSq
  simp only [Real.norm_eq_abs, sq_abs] at hnormSq
  have hgInt : (∫ u : ℝ, ‖g u‖^2) =
      ∫ u in Icc 0 b, Real.exp (-(2*σ)*u) * ‖F u‖^2 := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1
    funext u
    by_cases hu : u ∈ Icc 0 b
    · simp only [g, fσ, indicator_of_mem hu, norm_damped, Complex.ofReal_re, mul_pow]
      have hExp : Real.exp (-σ*u)^2 = Real.exp (-(2*σ)*u) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      rw [hExp, mul_comm]
    · simp [g, hu]
  rwa [hgInt] at hnormSq

end

end CylinderBand.Mellin

#print axioms CylinderBand.Mellin.norm_sq_Lp_eq_integral
#print axioms CylinderBand.Mellin.pairing_eq_inner
#print axioms CylinderBand.Mellin.norm_sq_Lp_of_memLp
#print axioms CylinderBand.Mellin.indicator_pairing
#print axioms CylinderBand.Mellin.finite_energy
