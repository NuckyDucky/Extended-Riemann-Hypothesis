import SuperZeta.QuarterLine.QuartetShiftContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The relative Mellin term at real inputs at least one remembers the isolated Dottie root. -/
namespace SuperZeta.MellinDottieRecovery

noncomputable section
open Complex Filter Set
open scoped ComplexConjugate Topology
open QuartetShiftContinuation

private abbrev strip : Set ℂ :=
  {s | (3/4 : ℝ) < s.re} ∩ ({s | (-1 : ℝ) < s.im} ∩ {s | s.im < 1})

private lemma strip_open : IsOpen strip :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))

private lemma strip_convex : Convex ℝ strip :=
  (convex_halfSpace_gt reLm.isLinear _).inter
    ((convex_halfSpace_gt imLm.isLinear _).inter (convex_halfSpace_lt imLm.isLinear _))

private def majorant (n : ℕ) : ℝ :=
  Real.exp (2 * Real.pi) * ((n : ℝ) + 1) ^ (-(3/2) : ℝ)

private lemma majorant_summable : Summable majorant := by
  have h := (Real.summable_nat_rpow.mpr (show -(3/2 : ℝ) < -1 by norm_num)).comp_injective
    Nat.succ_injective
  change Summable (fun n : ℕ => Real.exp (2 * Real.pi) * ((n : ℝ) + 1) ^ (-(3/2) : ℝ))
  simpa [Function.comp_def] using h.mul_left (Real.exp (2 * Real.pi))

private lemma mode_bound {z s : ℂ} {n : ℕ} (hs : s ∈ strip)
    (hz : (n : ℝ) + 1 ≤ ‖z‖) : ‖z ^ (-2*s)‖ ≤ majorant n := by
  obtain ⟨hr,hl,hu⟩ := hs
  change (3/4:ℝ) < s.re at hr
  change (-1:ℝ) < s.im at hl
  change s.im < 1 at hu
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn : z ≠ 0 := norm_pos_iff.mp (hp.trans_le hz)
  have h₁ : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hbase : ‖z‖ ^ (-(2*s.re)) ≤ ((n : ℝ) + 1) ^ (-(3/2) : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos hp hz (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith))
  have hang : 2*s.im*z.arg ≤ 2*Real.pi := by
    have hab := mul_le_mul (abs_le.mpr ⟨hl.le,hu.le⟩) (Complex.abs_arg_le_pi z)
      (abs_nonneg z.arg) (by norm_num : (0:ℝ) ≤ 1)
    have hh := le_abs_self (s.im*z.arg)
    rw [abs_mul] at hh
    nlinarith
  rw [show -2*s = -(2*s) by ring, Spectrum.quartet_mode_norm hn]
  simpa [majorant, mul_comm] using
    mul_le_mul hbase (Real.exp_le_exp.mpr hang) (Real.exp_pos _).le (Real.rpow_nonneg hp.le _)

private lemma upper_norm (n : ℕ) : (n : ℝ)+1 ≤ ‖upper n‖ := by
  have h := RootBounds.x_lower (Nat.succ_pos n)
    (by simpa using (UnitSpectrum.levelHeight_spec n).2)
  exact (by simpa [upper, RootBounds.u] using h : (n:ℝ)+1 ≤ (upper n).re).trans
    (Complex.re_le_norm _)

private lemma level_majorant (n : ℕ) {s : ℂ} (hs : s ∈ strip) :
    ‖levelDiff n s‖ ≤ 4 * majorant n := by
  have u := mode_bound hs (upper_norm n)
  have v := mode_bound (z:=conj (upper n)) hs (by simpa using upper_norm n)
  have h : (n : ℝ) + 1 ≤ ‖reference n‖ := by
    rw [reference, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three])
      (show 0 ≤ (n:ℝ)+1 by positivity)]
  have w := mode_bound hs h
  unfold levelDiff
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_ofNat]
  linarith [norm_add_le ((upper n)^(-2*s)) ((conj (upper n))^(-2*s))]

private lemma regularized_eq {s : ℂ} (hs : s ∈ strip) :
    regularized s = UnitSpectrum.continuation s := by
  have ds := Complex.differentiableOn_tsum_of_summable_norm (majorant_summable.mul_left 4)
    (fun n => (diff_differentiable n).differentiableOn (s:=strip)) strip_open
    (fun n w hw => level_majorant n hw)
  have ex : Differentiable ℂ (fun w : ℂ => -2*w) := by fun_prop
  have hd := Complex.ofReal_ne_zero.mpr UnitSpectrum.dottie_spec.1.1.ne'
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have np (w : ℂ) (hw : w ∈ strip) : 2*w ≠ 1 := by
    intro e
    have hh := congrArg Complex.re e
    have h : (3/4:ℝ) < w.re := hw.1
    simp [Complex.mul_re] at hh
    linarith
  have dz : DifferentiableOn ℂ (fun w : ℂ => riemannZeta (2*w)) strip :=
    fun w hw => ((Multiplicity.analytic_zeta (np w hw)).comp
      (Multiplicity.scale_analytic 2 w)).differentiableAt.differentiableWithinAt
  have dr : AnalyticOnNhd ℂ regularized strip := by
    apply DifferentiableOn.analyticOnNhd _ strip_open
    exact (((ex.const_cpow (.inl hd)).differentiableOn.add
      (((differentiableOn_const (2:ℂ)).mul (ex.const_cpow (.inl hp)).differentiableOn).mul dz)).add ds)
  let z : ℂ := ((7/8 : ℝ) : ℂ)
  have hz : z ∈ strip := by norm_num [strip,z]
  have he : regularized =ᶠ[𝓝 z] UnitSpectrum.continuation := by
    have h₀ : ∀ᶠ w : ℂ in 𝓝 z, (1/2:ℝ) < w.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num [z])
    have h₁ : ∀ᶠ w : ℂ in 𝓝 z, w.re < 1 :=
      (isOpen_lt continuous_re continuous_const).mem_nhds (by norm_num [z])
    filter_upwards [h₀,h₁] with w hw hw' using regularized_eq_original_strip hw hw'
  exact dr.eqOn_of_preconnected_of_eventuallyEq
    (fun w hw => UnitSpectrum.continuation_analytic (np w hw))
    strip_convex.isPreconnected hz he hs

/-- The real reference point paired to the upper root at index n, starting with π/2. -/
def halfPoint (n : ℕ) : ℝ := Real.pi*((n:ℝ)+1/2)

private lemma half_pos (n : ℕ) : 0 < halfPoint n := by unfold halfPoint; positivity

theorem half_lt_upper (n : ℕ) : halfPoint n < ‖upper n‖ := by
  obtain ⟨ht,he⟩ := UnitSpectrum.levelHeight_spec n
  have he' : QuartetRadius.level (UnitSpectrum.levelHeight n) = 2*Real.pi*(n+1:ℕ) := by
    simpa using he
  have hx := (QuartetShiftBounds.horizontal_strip ht he').1
  push_cast at hx
  have hx' : halfPoint n ≤ (upper n).re := by
    change Real.pi * ((n:ℝ)+1/2) ≤ RootBounds.x _
    linarith
  have hi : 0 < (upper n).im := ht
  have hmod := Complex.sq_norm (upper n)
  rw [Complex.normSq_apply] at hmod
  by_contra! h
  nlinarith [sq_nonneg ((upper n).re - ‖upper n‖),
    mul_self_le_mul_self (norm_nonneg _) (h.trans hx'), sq_pos_of_pos hi]

private lemma real_mode {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    (x : ℂ)^(-2*(σ:ℂ)) = ((x^(-(2*σ)):ℝ):ℂ) := by
  rw [Complex.ofReal_cpow hx.le]
  push_cast
  rw [neg_mul]

private lemma real_ref (n : ℕ) (σ : ℝ) :
    ((Reference.eigenvalue n : ℝ):ℂ)^(-(σ:ℂ)) = (((halfPoint n)^(-(2*σ)):ℝ):ℂ) := by
  rw [show -((σ:ℝ):ℂ) = ((-σ : ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_cpow]
  · congr 1
    change (halfPoint n ^ 2) ^ (-σ) = _
    rw [← Real.rpow_two, ← Real.rpow_mul (half_pos n).le]
    ring_nf
  · exact sq_nonneg _

/-- The contribution of one conjugate pair to the deficit from the isolated real root. -/
def gapTerm (n : ℕ) (σ : ℝ) : ℝ :=
  2*(halfPoint n)^(-(2*σ)) - ((upper n)^(-2*(σ:ℂ)) + (conj (upper n))^(-2*(σ:ℂ))).re

theorem gapTerm_bounds (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    0 < gapTerm n σ ∧ gapTerm n σ < 4*(halfPoint n)^(-(2*σ)) := by
  have h := Real.rpow_lt_rpow_of_neg (half_pos n) (half_lt_upper n) (show -(2*σ) < 0 by linarith)
  have mode {z : ℂ} (hn : ‖z‖ = ‖upper n‖) :
      |(z^(-2*(σ:ℂ))).re| < (halfPoint n)^(-(2*σ)) := by
    have hpos : 0 < ‖z‖ := hn.symm ▸ (half_pos n).trans (half_lt_upper n)
    apply (Complex.abs_re_le_norm _).trans_lt
    rw [show -2*(σ:ℂ) = -(2*(σ:ℂ)) by ring, Spectrum.quartet_mode_norm (norm_pos_iff.mp hpos)]
    simpa [hn] using h
  have a := abs_lt.mp (mode (z:=upper n) rfl)
  have b := abs_lt.mp (mode (z:=conj (upper n)) (by simp))
  unfold gapTerm
  rw [Complex.add_re]
  constructor <;> linarith

private lemma pair_hasSum {s : ℂ} (hs : s ∈ strip) :
    HasSum (fun n => (upper n)^(-2*s) + (conj (upper n))^(-2*s))
      (UnitSpectrum.continuation s - (UnitSpectrum.dottie:ℂ)^(-2*s)) := by
  have hr : (3/4:ℝ) < s.re := hs.1
  have hd := (Summable.of_norm_bounded (majorant_summable.mul_left 4)
    (fun n => level_majorant n hs)).hasSum
  have hr' := (reference_series (by linarith : 1/2 < s.re)).mul_left 2
  convert (hd.add hr').congr_fun (g:=fun n => (upper n)^(-2*s) + (conj (upper n))^(-2*s))
    (fun n => by dsimp [levelDiff]; ring) using 1
  rw [← regularized_eq hs]
  unfold regularized
  ring

/-- Twice this quantity bounds the difference between the real Dottie mode and the Mellin term. -/
def referenceReading (σ : ℝ) : ℝ :=
  (Spectrum.riemannFactor (σ:ℂ)*riemannZeta (2*(σ:ℂ))).re

private lemma reference_real_sum {σ : ℝ} (hs : 1/2 < σ) :
    HasSum (fun n => 2*(halfPoint n)^(-(2*σ))) (referenceReading σ) := by
  apply (Complex.hasSum_re (Reference.reference_hasSum (s:=(σ:ℂ)) hs)).congr_fun
  intro n
  rw [real_ref]
  simp

theorem gap_hasSum {σ : ℝ} (hs : 3/4 < σ) :
    HasSum (fun n => gapTerm n σ)
      (UnitSpectrum.dottie^(-(2*σ)) - (Reference.entireCorrection 1 (σ:ℂ)).re) := by
  have hstrip : (σ:ℂ) ∈ strip := ⟨hs,by norm_num,by norm_num⟩
  have hu := Complex.hasSum_re (pair_hasSum hstrip)
  have hr := reference_real_sum (show 1/2 < σ by linarith)
  convert hr.sub hu using 1
  · rfl
  · unfold referenceReading UnitSpectrum.continuation
    rw [real_mode UnitSpectrum.dottie_spec.1.1]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring

/-- The bound concerns the actual continued Mellin term, for every real input at least one. -/
theorem dottie_deficit {σ : ℝ} (hs : 1 ≤ σ) :
    0 < UnitSpectrum.dottie^(-(2*σ)) - (Reference.entireCorrection 1 (σ:ℂ)).re ∧
    UnitSpectrum.dottie^(-(2*σ)) - (Reference.entireCorrection 1 (σ:ℂ)).re <
      2 * referenceReading σ := by
  have hg := gap_hasSum (show 3/4 < σ by linarith)
  have hr := (reference_real_sum (show 1/2 < σ by linarith)).mul_left 2
  have h (n : ℕ) := gapTerm_bounds n (show 0 < σ by linarith)
  constructor
  · rw [← hg.tsum_eq]
    exact hg.summable.tsum_pos (fun n => (h n).1.le) 0 (h 0).1
  · rw [← hg.tsum_eq, ← hr.tsum_eq]
    apply Summable.tsum_lt_tsum (i:=0) _ _ hg.summable hr.summable
    · intro n
      change gapTerm n σ ≤ 2*(2*(halfPoint n)^(-(2*σ)))
      linarith [(h n).2]
    · change gapTerm 0 σ < 2*(2*(halfPoint 0)^(-(2*σ)))
      linarith [(h 0).2]

private lemma reference_one : referenceReading 1 = 1 := by
  unfold referenceReading Spectrum.riemannFactor
  simp only [Complex.ofReal_one, mul_one, riemannZeta_two, Complex.cpow_neg, Complex.cpow_ofNat]
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have e : 2*((Real.pi:ℂ)^2)⁻¹*((2:ℂ)^2-1)*((Real.pi:ℂ)^2/6) = 1 := by
    field_simp
    ring
  rw [e, Complex.one_re]

private lemma half_scale (n : ℕ) {σ : ℝ} (hs : 1 ≤ σ) :
    2*(halfPoint n)^(-(2*σ)) ≤
      (4/Real.pi^2)^(σ-1) * (2*(halfPoint n)^(-(2*1:ℝ))) := by
  have hp := half_pos n
  have hl : Real.pi/2 ≤ halfPoint n := by
    unfold halfPoint
    nlinarith [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α:=ℝ) n)]
  have hi : (halfPoint n)^(-(2:ℝ)) ≤ 4/Real.pi^2 := by
    calc
      _ ≤ (Real.pi/2)^(-(2:ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hl (by norm_num)
      _ = _ := by rw [Real.rpow_neg (by positivity),Real.rpow_two]; field_simp; norm_num
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) hi (sub_nonneg.mpr hs)
  have hp' : (halfPoint n)^(-(2*σ)) =
      (halfPoint n)^(-(2:ℝ)) * ((halfPoint n)^(-(2:ℝ)))^(σ-1) := by
    rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    congr 1
    ring
  rw [hp', mul_one]
  calc
    _ = ((halfPoint n)^(-(2:ℝ)))^(σ-1) * (2*(halfPoint n)^(-(2:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)

/-- Every real input σ ≥ 1 gives an explicit one-sided, exponentially decreasing error. -/
theorem dottie_deficit_explicit {σ : ℝ} (hs : 1 ≤ σ) :
    0 < UnitSpectrum.dottie^(-(2*σ)) - (Reference.entireCorrection 1 (σ:ℂ)).re ∧
    UnitSpectrum.dottie^(-(2*σ)) - (Reference.entireCorrection 1 (σ:ℂ)).re <
      2 * (4/Real.pi^2)^(σ-1) := by
  have hu := (reference_real_sum (σ:=1) (by norm_num)).mul_left ((4/Real.pi^2)^(σ-1))
  have hr := reference_real_sum (show 1/2 < σ by linarith)
  have hle := hr.tsum_eq ▸ (hr.summable.tsum_le_tsum (fun n => half_scale n hs) hu.summable)
  rw [hu.tsum_eq,reference_one,mul_one] at hle
  have h := dottie_deficit hs
  exact ⟨h.1,h.2.trans_le (by linarith)⟩

theorem mellin_im_zero {σ : ℝ} (hs : 1 ≤ σ) :
    (Reference.entireCorrection 1 (σ:ℂ)).im = 0 := by
  have hrσ : (3/4:ℝ) < σ := by linarith
  have hstrip : (σ:ℂ) ∈ strip := ⟨hrσ,by norm_num,by norm_num⟩
  have hu := Complex.hasSum_im (pair_hasSum hstrip)
  have href := Complex.hasSum_im (Reference.reference_hasSum (s:=(σ:ℂ)) (by
    change 1/2 < σ
    linarith))
  have hp (n : ℕ) :
      ((upper n)^(-2*(σ:ℂ)) + (conj (upper n))^(-2*(σ:ℂ))).im = 0 := by
    have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (upper_re_pos n))
    have he : (upper n).arg ≠ Real.pi := by
      intro e
      rw [e,abs_of_pos Real.pi_pos] at ha
      linarith [Real.pi_pos]
    have hexp : conj (-2*(σ:ℂ)) = -2*(σ:ℂ) := by
      rw [show -2*(σ:ℂ) = ((-(2*σ):ℝ):ℂ) by push_cast; ring]
      exact Complex.conj_ofReal _
    rw [Complex.conj_cpow _ _ he, hexp, Complex.add_im, Complex.conj_im, add_neg_cancel]
  have hr (n : ℕ) : (2 * ((Reference.eigenvalue n : ℝ):ℂ)^(-(σ:ℂ))).im = 0 := by
    rw [real_ref]
    simp
  have hu' := hu.tsum_eq
  have hr' := href.tsum_eq
  simp only [hp,tsum_zero] at hu'
  simp only [hr,tsum_zero] at hr'
  rw [UnitSpectrum.continuation,real_mode UnitSpectrum.dottie_spec.1.1] at hu'
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, sub_zero] at hu'
  linarith

/-- Directly turn a positive Mellin reading into an interval for the fold coordinate. -/
theorem dottie_enclosure {σ : ℝ} (hs : 1 ≤ σ)
    (hJ : 0 < (Reference.entireCorrection 1 (σ:ℂ)).re) :
    ((Reference.entireCorrection 1 (σ:ℂ)).re + 2*(4/Real.pi^2)^(σ-1))^(-(1/(2*σ))) <
       UnitSpectrum.dottie ∧
    UnitSpectrum.dottie < (Reference.entireCorrection 1 (σ:ℂ)).re^(-(1/(2*σ))) := by
  have h := dottie_deficit_explicit hs
  have hd := UnitSpectrum.dottie_spec.1.1
  have hp : 0 < 2*σ := by linarith
  have hexp : -(1/(2*σ)) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hp)
  have hid : (UnitSpectrum.dottie^(-(2*σ)))^(-(1/(2*σ))) = UnitSpectrum.dottie := by
    rw [← Real.rpow_mul hd.le, show (-(2*σ)) * (-(1/(2*σ))) = 1 by field_simp]
    exact Real.rpow_one _
  constructor
  · rw [← hid]
    exact Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hd _) (by linarith [h.2]) hexp
  · rw [← hid]
    exact Real.rpow_lt_rpow_of_neg hJ (by linarith [h.1]) hexp

private lemma base_lt_half : (4/Real.pi^2 : ℝ) < 1/2 := by
  apply (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
  nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]

theorem integer_mellin_positive (n : ℕ) (hn : 1 ≤ n) :
    0 < (Reference.entireCorrection 1 (n:ℂ)).re := by
  by_cases h₁ : n = 1
  · subst n
    norm_num [Reference.entireCorrection_one (q:=1) (by norm_num)]
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hb : (4/Real.pi^2:ℝ)^(n-1:ℝ) ≤ (4/Real.pi^2) :=
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith [base_lt_half])
      (show (1:ℝ) ≤ n-1 by linarith)).trans_eq (Real.rpow_one _)
  have hd : UnitSpectrum.dottie ≤ 1 :=
    UnitSpectrum.dottie_spec.2.trans_le (Real.cos_le_one _)
  have hlead := Real.one_le_rpow_of_pos_of_le_one_of_nonpos UnitSpectrum.dottie_spec.1.1 hd
    (show -(2*(n:ℝ)) ≤ 0 by linarith)
  have hJ := (dottie_deficit_explicit (σ:=(n:ℝ)) (by linarith)).2
  push_cast at hJ
  linarith [base_lt_half]

/-- One integer Mellin reading and the known error give both endpoints, at every rank n ≥ 1. -/
theorem integer_enclosure (n : ℕ) (hn : 1 ≤ n) :
    ((Reference.entireCorrection 1 (n:ℂ)).re + 2*(4/Real.pi^2)^(n-1:ℝ))^(-(1/(2*(n:ℝ)))) <
       UnitSpectrum.dottie ∧
    UnitSpectrum.dottie < (Reference.entireCorrection 1 (n:ℂ)).re^(-(1/(2*(n:ℝ)))) := by
  simpa using dottie_enclosure (σ:=(n:ℝ)) (by exact_mod_cast hn) (by simpa using integer_mellin_positive n hn)

theorem deficit_tends_to_zero :
    Tendsto (fun σ : ℝ => UnitSpectrum.dottie^(-(2*σ)) -
      (Reference.entireCorrection 1 (σ:ℂ)).re) atTop (𝓝 0) := by
  have hb := tendsto_rpow_atTop_of_base_lt_one (4/Real.pi^2)
    (by linarith [show (0:ℝ) < 4/Real.pi^2 by positivity]) (by linarith [base_lt_half])
  have hsub : Tendsto (fun σ : ℝ => σ-1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  apply squeeze_zero' _ _ (by simpa using (hb.comp hsub).const_mul 2)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with σ hσ using (dottie_deficit_explicit hσ).1.le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with σ hσ using (dottie_deficit_explicit hσ).2.le

#print axioms half_lt_upper
#print axioms gapTerm_bounds
#print axioms gap_hasSum
#print axioms dottie_deficit
#print axioms dottie_deficit_explicit
#print axioms mellin_im_zero
#print axioms dottie_enclosure
#print axioms integer_mellin_positive
#print axioms integer_enclosure
#print axioms deficit_tends_to_zero

end
end SuperZeta.MellinDottieRecovery
