import FieldTarget
import GaussianLogDerivativeDisk
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind
import DedekindMixedThetaTail
import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta
import DedekindMixedTheta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.AbsMax

/- Local order equivalence -/
noncomputable section
namespace PrimeOrb.Continuous
open OAI.NumberTheory.ExtendedRiemannHypothesis
/-- The pole at one is excluded. -/
def orderMatch (f F : ℂ → ℂ) (β : ℝ) :=
  ∀ z : ℂ, β < z.re → z.re < 1 →
    meromorphicOrderAt f z = 3 * meromorphicOrderAt F z

theorem remove_one {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}
    (hf : IsContinuation K f) {s : ℂ} (hs : s ≠ 1) :
    meromorphicOrderAt (meromorphicZeta f) s = meromorphicOrderAt f s := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z-1) s := analyticAt_id.sub analyticAt_const
  change meromorphicOrderAt (f / (fun z : ℂ => z-1)) s = _
  rw [meromorphicOrderAt_div (hf.entire.analyticAt _).meromorphicAt ha.meromorphicAt,
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (sub_ne_zero.mpr hs),sub_zero]


end PrimeOrb.Continuous
end

/- Polynomial bounds and central values -/
/-!
The growth and center estimates from L37/revision-work/verification/cylinder-channels/comparison/source.
The six comparison modules are compiled together at their original definitions.
The FieldGrowth component retains center_lower and the right-edge argument from
right_nonzero, with the domain restricted to Re(s) ≥ 1. No individual zero
condition is required.
-/
/- FieldGrowth.lean at SHA-256 75a5ffb3bc55825d5fb40c1a87c1082bda0b8321b5082ec36cee4a826016dde9 -/
namespace FieldTarget.PrimePairs.FieldGrowth

open ArtinPrimitiveRootsConjecture Complex Metric Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Arith Artin.Dedekind
open scoped Topology
attribute [local instance] Thesis.assemblyStepLTheory

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

theorem nonzero_closed_right (hg : IsContinuation K g)
    {s : ℂ} (hs : 1 ≤ s.re) : g s ≠ 0 := by
  by_cases h : s = 1
  · exact h.symm ▸ hg.one_ne_zero
  have ho := Primes.hecke_residue (1 : CFT.Hecke K) hs
  rw [← hg.meromorphicZeta_eq_L] at ho
  have he : meromorphicOrderAt (meromorphicZeta g) s = 0 := by
    simpa [h, WithTop.untop₀_eq_zero, hg.order_ne_top] using ho
  intro hz
  exact (ne_of_gt (hg.order_pos_iff.mpr hz)) he

theorem center_lower (hg : IsContinuation K g) :
    ∃ b > 0, ∀ c : ℂ, c.re = 2 → b ≤ ‖g c‖ := by
  let M := ∑' I : Ideal (𝓞 K), ‖weight K 2 I‖
  have hm := (weight_sum K (s := 2) (by norm_num)).summable.norm
  refine ⟨(Real.exp M)⁻¹, by positivity, fun c hc => ?_⟩
  have hc' : 1 < c.re := by linarith
  rw [hg.eqOn c hc', norm_mul]
  have h1 : 1 ≤ ‖c - 1‖ := by
    have h := re_le_norm (c - 1)
    rw [sub_re, hc, one_re] at h
    linarith
  refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) h1)
  have hp := (euler K hc').norm
  apply ge_of_tendsto hp
  refine Eventually.of_forall fun S => ?_
  simp only [norm_inv, Finset.prod_inv_distrib]
  have hn (v : FinPlace K) : 1 < v.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hn' (v : FinPlace K) : ‖weight K c v.asIdeal‖ < 1 := by
    rw [weight, norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (hn v)), neg_re, hc]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn v) (by norm_num)
  refine inv_anti₀ (by
    refine Finset.prod_pos fun v _ => norm_pos_iff.mpr (sub_ne_zero.mpr fun he => ?_)
    have hh := hn' v
    rw [← he, norm_one] at hh
    exact lt_irrefl _ hh) ?_
  let e : FinPlace K ↪ Ideal (𝓞 K) := ⟨fun v => v.asIdeal,
    fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h⟩
  have hsum := hm.sum_le_tsum (S.map e) (fun _ _ => norm_nonneg _)
  rw [Finset.sum_map] at hsum
  refine le_trans ?_ (Real.exp_le_exp.mpr hsum)
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  have hw : ‖weight K c v.asIdeal‖ = ‖weight K 2 (e v)‖ := by
    change ‖weight K c v.asIdeal‖ = ‖weight K 2 v.asIdeal‖
    simp only [weight,
      norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (hn v)), neg_re, hc, re_ofNat]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, hw, add_comm]
  exact Real.add_one_le_exp _


end FieldTarget.PrimePairs.FieldGrowth
#print axioms FieldTarget.PrimePairs.FieldGrowth.nonzero_closed_right
#print axioms FieldTarget.PrimePairs.FieldGrowth.center_lower

/- ThetaStrip.lean at SHA-256 013b7b92d4804cbda42a571c2cce00b987d4457deec3f3677fd824266fa5963a -/
namespace FieldTarget.PrimePairs.ThetaStrip
open ArtinPrimitiveRootsConjecture Complex MeasureTheory Set
open DedekindZetaZeroFree.AbelianQuotient
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

/-- Recover the same completed mixed theta integral on either side of the strip.
This is the global off-pole form of the project's mixed theta continuation. -/
theorem uncomplete (hg : IsContinuation K g) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    meromorphicZeta g z = zetaGammaReciprocal K z * (Theta.mixedThetaPair K).Λ z := by
  let P : WeakFEPair ℂ := Theta.mixedThetaPair K
  have hk : P.k = 1 := Theta.mixedThetaPair_k K
  obtain ⟨u, hu, hqu⟩ :=
    entire_division_at_zero (zetaGammaReciprocal K)
      (zetaGammaReciprocal_differentiable K) (zetaGammaReciprocal_zero K)
  let Z : ℂ → ℂ := fun w => zetaGammaReciprocal K w * P.Λ₀ w - u w * P.f₀
    - zetaGammaReciprocal K w * (P.ε / (1 - w)) * P.g₀
  have hZ : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) ∧
      ∀ w : ℂ, w ≠ 0 → w ≠ 1 → Z w = zetaGammaReciprocal K w * P.Λ w :=
    weakFE_uncompletion P hk (zetaGammaReciprocal K) u
      (zetaGammaReciprocal_differentiable K) hu hqu
  have hD : IsDedekindZeta K Z := by
    refine ⟨hZ.1, ?_⟩
    intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
    have hw1 : w ≠ 1 := by rintro rfl; norm_num at hw
    have hm : P.Λ w = zetaGammaFactor K w * NumberField.dedekindZeta K w :=
      (P.hasMellin (s := w) (by rwa [hk])).2.symm.trans
        (Theta.hasMellin_mixedThetaPair K hw).2
    rw [hZ.2 w hw0 hw1, hm, ← mul_assoc, zetaGammaReciprocal_mul_factor K w hw, one_mul]
  have hG : IsDedekindZeta K (meromorphicZeta g) :=
    ⟨fun _ hs => (hg.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hg.meromorphicZeta_eq hs⟩
  exact (continuation_eq_off_one hG hD h1).trans (hZ.2 z h0 h1)

end FieldTarget.PrimePairs.ThetaStrip
#print axioms FieldTarget.PrimePairs.ThetaStrip.uncomplete

/- GammaEdges.lean at SHA-256 ba8abae5e4e60afb5a6a51051b601f4f908bf0537d6da66e9f891f86de3bad3c -/
namespace FieldTarget
open DedekindZetaZeroFree.AbelianQuotient NumberField.InfinitePlace
open scoped ComplexConjugate
-- Euler integral and reflection estimates adapted from GaussianVaughanGammaStrip.
open Complex MeasureTheory Set

private theorem gamma_norm_le_real {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hx),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp

private theorem norm_sin_le_exp_abs_im (s : ℂ) :
    ‖Complex.sin s‖ ≤ Real.exp |s.im| := by
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, norm_ofNat]
  have h₁ : ‖Complex.exp (-s * I)‖ ≤ Real.exp |s.im| := by
    rw [Complex.norm_exp]
    simpa [mul_re] using Real.exp_le_exp.mpr (le_abs_self s.im)
  have h₂ : ‖Complex.exp (s * I)‖ ≤ Real.exp |s.im| := by
    rw [Complex.norm_exp]
    simpa [mul_re] using Real.exp_le_exp.mpr (neg_le_abs s.im)
  linarith [norm_sub_le (Complex.exp (-s * I)) (Complex.exp (s * I))]

/-- Reflected Gamma gives an exponential growth envelope for the reciprocal
across the strip used to control the entire uncompleted Gaussian factor. -/
private theorem inv_gamma_bound_on_strip :
    ∃ C > 0, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖(Complex.Gamma s)⁻¹‖ ≤ C * Real.exp (Real.pi * |s.im|) := by
  let B := max (Real.Gamma 2) (Real.Gamma 5)
  have hB : 0 < B := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2)).trans_le (le_max_left _ _)
  refine ⟨B / Real.pi, div_pos hB Real.pi_pos, fun s hs₁ hs₂ ht => ?_⟩
  let u := s - 3
  let g := Complex.Gamma (4 - s)
  let S := Complex.sin ((Real.pi : ℂ) * u)
  have him : s.im ≠ 0 := by intro h; rw [h, abs_zero] at ht; norm_num at ht
  have hnon (r : ℝ) : s - (r : ℂ) ≠ 0 := by
    intro h
    apply him
    simpa using congrArg Complex.im h
  have hγ : Complex.Gamma u ≠ 0 :=
    Complex.Gamma_ne_zero (fun n h => him (by simpa [u, sub_im] using congrArg Complex.im h))
  have hg : ‖g‖ ≤ B := by
    have hre : (4 - s).re = 4 - s.re := by simp [sub_re]
    apply (gamma_norm_le_real (by rw [hre]; linarith)).trans
    exact Real.convexOn_Gamma.le_max_of_mem_Icc (by norm_num) (by norm_num)
      ⟨by rw [hre]; linarith, by rw [hre]; linarith⟩
  have hgn : g ≠ 0 := Complex.Gamma_ne_zero fun n h => by
    have he := congrArg Complex.re h
    simp [sub_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hreflect : Complex.Gamma u * g = (Real.pi : ℂ) / S := by
    have hu : 1 - u = 4 - s := by dsimp [u]; ring
    simpa only [g, S, hu] using Complex.Gamma_mul_Gamma_one_sub u
  have hS : S ≠ 0 := by
    intro h
    rw [h, div_zero] at hreflect
    exact mul_ne_zero hγ hgn hreflect
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hinv : (Complex.Gamma u)⁻¹ = g * S / (Real.pi : ℂ) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_div_assoc, ← mul_assoc, hreflect, div_mul_cancel₀ _ hS, div_self hπ]
  have hSbd : ‖S‖ ≤ Real.exp (Real.pi * |s.im|) := by
    dsimp only [S]
    have he : |((Real.pi : ℂ) * u).im| = Real.pi * |s.im| := by
      simp [mul_im, u, sub_im, abs_mul, abs_of_pos Real.pi_pos]
    simpa only [he] using norm_sin_le_exp_abs_im ((Real.pi : ℂ) * u)
  have huBd : ‖(Complex.Gamma u)⁻¹‖ ≤ B / Real.pi * Real.exp (Real.pi * |s.im|) := by
    rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc
      _ ≤ B * Real.exp (Real.pi * |s.im|) / Real.pi :=
        div_le_div_of_nonneg_right (mul_le_mul hg hSbd (norm_nonneg S) hB.le) Real.pi_pos.le
      _ = _ := by ring
  have hstep (r : ℝ) : Complex.Gamma (s - (r : ℂ) + 1) =
      (s - (r : ℂ)) * Complex.Gamma (s - (r : ℂ)) :=
    Complex.Gamma_add_one _ (hnon r)
  have h₁ : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa using hstep 1
  have h₂ : Complex.Gamma (s - 1) = (s - 2) * Complex.Gamma (s - 2) := by
    simpa only [Complex.ofReal_ofNat, show s - 2 + 1 = s - 1 by ring] using hstep 2
  have h₃ : Complex.Gamma (s - 2) = (s - 3) * Complex.Gamma u := by
    simpa only [Complex.ofReal_ofNat, show s - 3 + 1 = s - 2 by ring, u] using hstep 3
  have hlow (r : ℝ) : 1 ≤ ‖s - (r : ℂ)‖ := ht.trans (by
    simpa only [sub_im, ofReal_im, sub_zero] using Complex.abs_im_le_norm (s - (r : ℂ)))
  rw [h₁, h₂, h₃]
  simp only [mul_inv, norm_mul]
  refine le_trans ?_ huBd
  have h₁' : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using hlow 1)
  have h₂' : ‖(s - 2)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using hlow 2)
  have h₃' : ‖(s - 3)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using hlow 3)
  calc
    _ ≤ 1 * (1 * (1 * ‖(Complex.Gamma u)⁻¹‖)) := by gcongr
    _ = _ := by simp
variable (K : Type) [Field K] [NumberField K]

private theorem discr_pow_norm (u : ℂ) :
    ‖(((|NumberField.discr K| : ℤ) : ℂ) ^ u)‖ =
      ((|NumberField.discr K| : ℤ) : ℝ) ^ u.re := by
  have h : (0 : ℝ) < ((|NumberField.discr K| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  simpa only [Complex.ofReal_intCast] using Complex.norm_cpow_eq_rpow_re_of_pos h u

private theorem step_norm (a w : ℂ) :
    ‖a * w / 2 / (Real.pi : ℂ)‖ ≤ ‖a‖ * ‖w‖ := by
  rw [norm_div, norm_div, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)).trans
    (div_le_self (by positivity) (by norm_num))

private theorem cancel_norm (a b : ℂ) (x : ℝ) (hx : 0 ≤ x)
    (h : ‖b‖ ≤ ‖a‖ * x) : ‖a⁻¹‖ * ‖b‖ ≤ x := by
  rw [norm_inv]
  by_cases ha : a = 0
  · simpa [ha] using hx
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖a‖⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ha) _)

theorem gamma_ratio_left_edge :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ z : ℂ, z.re = -1 / 2 →
      ‖zetaGammaReciprocal K z * dedekindGammaFactor K (1 - z)‖ ≤ A * ‖z + 2‖ ^ d := by
  let D : ℝ := (|NumberField.discr K| : ℤ)
  have hD : 0 < D := by
    unfold D
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  refine ⟨D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ), by positivity,
    nrRealPlaces K + 2 * nrComplexPlaces K, fun z hz => ?_⟩
  have h0 : z ≠ 0 := by intro h; simp [h] at hz; norm_num at hz
  have h1 : z + 1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [hz] at he
  have he : 1 - z = conj (z + 2) := by apply Complex.ext <;> norm_num [hz]
  have ha : ‖z‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num [hz]
  have hb : ‖z + 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num [hz]
  have hr : ‖(Gammaℝ z)⁻¹‖ * ‖Gammaℝ (1 - z)‖ ≤ ‖z + 2‖ := by
    apply cancel_norm _ _ _ (norm_nonneg _)
    rw [he, Gammaℝ_conj, norm_conj, Gammaℝ_add_two h0]
    exact (step_norm _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have hc : ‖(Gammaℂ z)⁻¹‖ * ‖Gammaℂ (1 - z)‖ ≤ ‖z + 2‖ ^ 2 := by
    apply cancel_norm _ _ _ (by positivity)
    rw [he, Gammaℂ_conj, norm_conj, show z + 2 = z + 1 + 1 by ring,
      Gammaℂ_add_one h1, Gammaℂ_add_one h0]
    refine (step_norm _ _).trans ?_
    rw [show z + 1 + 1 = z + 2 by ring, sq, ← mul_assoc]
    exact mul_le_mul ((step_norm _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
      hb (norm_nonneg _) (by positivity)
  simp only [zetaGammaReciprocal, dedekindGammaFactor, norm_mul, norm_pow, discr_pow_norm,
    show (-z / 2).re = 1 / 4 by rw [div_ofNat_re, neg_re, hz]; norm_num,
    show ((1 - z) / 2).re = 3 / 4 by rw [div_ofNat_re, sub_re, one_re, hz]; norm_num]
  rw [pow_add, pow_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hr (nrRealPlaces K))
      (pow_le_pow_left₀ (by positivity) hc (nrComplexPlaces K)) (by positivity) (by positivity))
    (by positivity))
  unfold D
  simp only [mul_pow]
  ac_rfl


theorem gamma_reciprocal_strip :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ,
      -1 / 2 ≤ z.re → z.re ≤ 3 / 2 → 2 ≤ |z.im| →
      ‖zetaGammaReciprocal K z‖ ≤ A * Real.exp (B * |z.im|) := by
  obtain ⟨C, hC, h⟩ := inv_gamma_bound_on_strip
  let D : ℝ := (|NumberField.discr K| : ℤ)
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast Int.add_one_le_of_lt (abs_pos.mpr (NumberField.discr_ne_zero K))
  have hp := (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
  let P := 2 * Real.pi
  have hP : 1 ≤ P := by unfold P; linarith
  have hP' : 0 < P := by linarith
  have hD' : 0 < D := by linarith
  refine ⟨D * (Real.pi * C) ^ nrRealPlaces K *
    (P ^ 2 * C) ^ nrComplexPlaces K, by positivity,
    ((nrRealPlaces K : ℝ) + nrComplexPlaces K) * Real.pi, by positivity,
    fun z hl hu ht => ?_⟩
  let E := Real.exp (Real.pi * |z.im|)
  have hd : ‖(((|NumberField.discr K| : ℤ) : ℂ) ^ (-z / 2))‖ ≤ D := by
    rw [discr_pow_norm]
    exact (Real.rpow_le_rpow_of_exponent_le hD
      (show (-z / 2).re ≤ 1 by rw [div_ofNat_re, neg_re]; linarith)).trans_eq (Real.rpow_one _)
  have hr : ‖(Gammaℝ z)⁻¹‖ ≤ Real.pi * C * E := by
    have he : |(z / 2).im| = |z.im| / 2 := by rw [div_ofNat_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hg := h (z / 2) (by rw [div_ofNat_re]; linarith) (by rw [div_ofNat_re]; linarith)
      (by rw [he]; linarith)
    have hg' : ‖(Gamma (z / 2))⁻¹‖ ≤ C * E := by
      apply hg.trans
      unfold E
      rw [he]
      gcongr
      linarith
    rw [Gammaℝ, mul_inv, norm_mul, ← cpow_neg, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      mul_assoc Real.pi C E]
    exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hp
      (show (-(-z / 2)).re ≤ 1 by rw [neg_re, div_ofNat_re, neg_re]; linarith)).trans_eq
      (Real.rpow_one _)) hg' (norm_nonneg _) Real.pi_pos.le
  have hc : ‖(Gammaℂ z)⁻¹‖ ≤ P ^ 2 * C * E := by
    have hg : ‖(Gamma z)⁻¹‖ ≤ C * E := h z (by linarith) (by linarith) (by linarith)
    rw [Gammaℂ, mul_inv, mul_inv, norm_mul, norm_mul, norm_inv, norm_ofNat,
      ← cpow_neg, neg_neg, show (2 : ℂ) * Real.pi = (P : ℂ) by simp [P],
      norm_cpow_eq_rpow_re_of_pos hP', mul_assoc (P ^ 2) C E]
    have hx : P ^ z.re ≤ P ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le hP (show z.re ≤ (2 : ℕ) by norm_num; linarith)).trans_eq
        (Real.rpow_natCast _ _)
    exact mul_le_mul ((mul_le_of_le_one_left (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)).trans hx)
      hg (norm_nonneg _) (by positivity)
  rw [zetaGammaReciprocal, norm_mul, norm_mul, norm_pow, norm_pow]
  refine le_trans (mul_le_mul (mul_le_mul hd
    (pow_le_pow_left₀ (norm_nonneg _) hr (nrRealPlaces K)) (by positivity) hD'.le)
    (pow_le_pow_left₀ (norm_nonneg _) hc (nrComplexPlaces K)) (by positivity) (by positivity)) ?_
  unfold E
  rw [mul_assoc _ Real.pi |z.im|, add_mul, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul]
  simp only [mul_pow]
  exact le_of_eq (by ring)

#print axioms FieldTarget.gamma_ratio_left_edge
#print axioms FieldTarget.gamma_reciprocal_strip
end FieldTarget

/- ThetaEdges.lean at SHA-256 6f6abeca04b569d4f7332bded91787591cf58c2fa1b564732fba1acb4d0368f2 -/
namespace FieldTarget.PrimePairs.ThetaEdges

open Complex NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Arith Artin.Dedekind
open DedekindZetaZeroFree.AbelianQuotient

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

private theorem zeta_bound (K : Type) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 3 / 2 ≤ z.re → ‖dedekindZeta K z‖ ≤ M := by
  have hm := (weight_sum K (s := 3 / 2) (by norm_num)).summable.norm
  refine ⟨∑' I : Ideal (𝓞 K), ‖weight K (3 / 2) I‖,
    tsum_nonneg (fun _ => norm_nonneg _), fun z hz => ?_⟩
  have hs := weight_sum K (s := z) (by linarith)
  rw [← hs.tsum_eq]
  apply (norm_tsum_le_tsum_norm hs.summable.norm).trans
  refine hs.summable.norm.tsum_le_tsum (fun I => ?_) hm
  by_cases h : I.absNorm = 0
  · have hn : -z ≠ 0 := neg_ne_zero.mpr (by rintro rfl; norm_num at hz)
    rw [weight, h, Nat.cast_zero, zero_cpow hn, norm_zero]
    exact norm_nonneg _
  have hp := Nat.pos_of_ne_zero h
  rw [weight, weight, norm_natCast_cpow_of_pos hp, norm_natCast_cpow_of_pos hp, neg_re,
    neg_re, div_ofNat_re, re_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_of_lt hp)
    (neg_le_neg hz)

theorem right (hg : IsContinuation K g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 3 / 2 ≤ z.re → ‖g z‖ ≤ A * ‖z + 2‖ := by
  obtain ⟨M, hM, hζ⟩ := zeta_bound K
  refine ⟨M, hM, fun z hz => ?_⟩
  have hn : ‖z - 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num
    nlinarith
  rw [hg.eqOn z (by linarith), norm_mul, mul_comm]
  exact mul_le_mul (hζ z hz) hn (norm_nonneg _) hM

theorem left (hg : IsContinuation K g) :
    ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ ∀ z : ℂ, z.re = -1 / 2 →
      ‖g z‖ ≤ A * ‖z + 2‖ ^ d := by
  obtain ⟨A, hA, d, hratio⟩ := gamma_ratio_left_edge K
  obtain ⟨M, hM, hζ⟩ := zeta_bound K
  refine ⟨A * M, d + 1, by positivity, fun z hz => ?_⟩
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have h1 : z ≠ 1 := by rintro rfl; norm_num at hz
  have hr : 3 / 2 ≤ (1 - z).re := by norm_num [hz]
  have hr' : 1 < (1 - z).re := by linarith
  let P := Theta.mixedThetaPair K
  have hk : P.k = 1 := Theta.mixedThetaPair_k K
  have he : P.Λ z = P.Λ (1 - z) :=
    DedekindZetaZeroFree.Hecke.weakFEPair_selfDual_reflection P hk
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_selfDual K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_g₀_eq_f₀ K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K) z h0 h1
  have hm : P.Λ (1 - z) = dedekindGammaFactor K (1 - z) * dedekindZeta K (1 - z) :=
    (P.hasMellin (s := 1 - z) (by rwa [hk])).2.symm.trans
      (Theta.hasMellin_mixedThetaPair K hr').2
  have hu : meromorphicZeta g z = zetaGammaReciprocal K z * P.Λ z :=
    ThetaStrip.uncomplete hg h0 h1
  rw [he, hm, ← mul_assoc] at hu
  have hn : ‖z - 1‖ = ‖z + 2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num [hz]
  have hg' : g z = meromorphicZeta g z * (z - 1) := by
    rw [meromorphicZeta, div_mul_cancel₀ _ (sub_ne_zero.mpr h1)]
  rw [hg', hu, norm_mul, norm_mul, hn, pow_succ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (hratio z hz) (hζ _ hr)
    (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq (by ring)

end FieldTarget.PrimePairs.ThetaEdges

#print axioms FieldTarget.PrimePairs.ThetaEdges.right
#print axioms FieldTarget.PrimePairs.ThetaEdges.left

/- VerticalTransfer.lean at SHA-256 658e550292d5f3e5fafdf33e2254db8db53479a54f70d0c2d512470a0cc2aefb -/
namespace FieldTarget.PrimePairs

open Asymptotics Complex Filter Set
open scoped Topology

/-- Normalize by a power of the shifted coordinate and transfer the edge bounds
through the strip. The growth hypothesis only concerns the two unbounded ends. -/
theorem polynomial_of_edges {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (left : ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ ∀ z : ℂ, z.re = -1/2 → ‖g z‖ ≤ A * ‖z+2‖ ^ d)
    (right : ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 3/2 ≤ z.re → ‖g z‖ ≤ A * ‖z+2‖)
    (strip : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z : ℂ, -1/2 ≤ z.re → z.re ≤ 3/2 →
      2 ≤ |z.im| → ‖g z‖ ≤ A * Real.exp (B * |z.im|) * ‖z+2‖) :
    ∃ (A : ℝ) (n : ℕ), 0 < A ∧ ∀ z : ℂ, 1/2 < z.re → z.re < 7/2 →
      ‖g z‖ ≤ A * (1 + ‖z‖)^n := by
  obtain ⟨L, d, hL, hleft⟩ := left
  obtain ⟨R, hR, hright⟩ := right
  obtain ⟨A, B, hA, hB, hstrip⟩ := strip
  let C := L + R + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let f := fun z : ℂ => g z / (z + 2) ^ (d + 1)
  have hone (z : ℂ) (hz : -1/2 ≤ z.re) : 1 ≤ ‖z + 2‖ := by
    have h := Complex.re_le_norm (z + 2)
    norm_num [add_re] at h
    linarith
  have hpow (z : ℂ) (hz : -1/2 ≤ z.re) : ‖z + 2‖ ≤ ‖z + 2‖ ^ (d + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hone z hz))
  have hiff (z : ℂ) (hz : -1/2 ≤ z.re) (M : ℝ) :
      ‖f z‖ ≤ M ↔ ‖g z‖ ≤ M * ‖z + 2‖ ^ (d + 1) := by
    dsimp [f]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith [hone z hz]) _)]
  have hdiff : DiffContOnCl ℂ f (re ⁻¹' Ioo (-1/2 : ℝ) (3/2)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hclosure : closure (re ⁻¹' Ioo (-1/2 : ℝ) (3/2)) ⊆ re ⁻¹' Icc (-1/2 : ℝ) (3/2) :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)
    have hden : (z + 2 : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [hone z (hclosure hz).1])
    have hlin : DifferentiableAt ℂ (fun w : ℂ => w + 2) z := differentiableAt_id.add_const 2
    exact ((hg z).div (hlin.pow (d + 1)) (pow_ne_zero _ hden)).differentiableWithinAt
  have hgrowth : ∃ c < Real.pi / (3/2 - (-1/2 : ℝ)), ∃ D,
      f =O[comap (|·.im|) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-1/2 : ℝ) (3/2))]
        (fun z => Real.exp (D * Real.exp (c * |z.im|))) := by
    refine ⟨1 / 2, by linarith [Real.pi_gt_three], 2 * B, ?_⟩
    apply IsBigO.of_bound A
    have hLate : ∀ᶠ z : ℂ in comap (|·.im|) atTop, 2 ≤ |z.im| :=
      (eventually_ge_atTop (2 : ℝ)).comap _
    have hInside : ∀ᶠ z : ℂ in comap (|·.im|) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-1/2 : ℝ) (3/2)),
        z ∈ re ⁻¹' Ioo (-1/2 : ℝ) (3/2) :=
      eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hz)
    filter_upwards [hLate.filter_mono inf_le_left, hInside] with z ht hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hiff z hz.1.le]
    refine (hstrip z hz.1.le hz.2.le ht).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
        (hpow z hz.1.le) (norm_nonneg _) (by positivity))
    have hle : |z.im| ≤ 2 * Real.exp (1 / 2 * |z.im|) := by
      linarith [Real.add_one_le_exp (1 / 2 * |z.im|)]
    linarith [mul_le_mul_of_nonneg_left hle hB]
  have hLeft (z : ℂ) (hz : z.re = -1/2) : ‖f z‖ ≤ C := by
    rw [hiff z hz.ge, pow_succ]
    refine (hleft z hz).trans (mul_le_mul (by dsimp [C]; linarith) ?_ (by positivity) hC.le)
    exact le_mul_of_one_le_right (by positivity) (hone z hz.ge)
  have hRight (z : ℂ) (hz : 3/2 ≤ z.re) : ‖g z‖ ≤ C * ‖z + 2‖ ^ (d + 1) :=
    (hright z hz).trans (mul_le_mul (by dsimp [C]; linarith) (hpow z (by linarith))
      (norm_nonneg _) hC.le)
  have hedge (z : ℂ) (hz : z.re = 3/2) : ‖f z‖ ≤ C :=
    (hiff z (by linarith) C).mpr (hRight z hz.ge)
  refine ⟨C * 2 ^ (d + 1), d + 1, by positivity, fun z hz _ => ?_⟩
  have hlo : -1/2 ≤ z.re := by linarith
  have hmain : ‖g z‖ ≤ C * ‖z + 2‖ ^ (d + 1) := by
    rcases le_total z.re (3/2) with hi | hi
    · exact (hiff z hlo C).mp (PhragmenLindelof.vertical_strip hdiff hgrowth hLeft hedge hlo hi)
    · exact hRight z hi
  have hnorm : ‖z + 2‖ ≤ 2 * (1 + ‖z‖) := by
    refine (norm_add_le _ _).trans ?_
    norm_num
    linarith [norm_nonneg z]
  rw [mul_assoc, ← mul_pow]
  exact hmain.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) hC.le)

end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.polynomial_of_edges

/- FieldPolynomial.lean at SHA-256 b4a628534bb6b2df0e589ee8f55279db6c1c856ba2ecb31d3281f1ce69af7459 -/
namespace FieldTarget.PrimePairs.FieldPolynomial
open Complex MeasureTheory Set
open DedekindZetaZeroFree.AbelianQuotient
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable (K : Type) [Field K] [NumberField K]

/-- Both folded Mellin powers are bounded by t on the expanded strip.
One convergent real moment controls every height. -/
theorem bounded_regular :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖(Theta.mixedThetaPair K).Λ₀ z‖ ≤ A := by
  let P := Theta.mixedThetaPair K
  let q := fun t : ℝ => ‖(t : ℂ) ^ ((2 : ℂ) - 1) * (P.f t - P.f₀)‖
  have hq : IntegrableOn q (Ioi 1) :=
    (DedekindZetaZeroFree.Hecke.mellinSplitRemainder_f_integrable
      P (Theta.mixedThetaPair_k K) 2).norm
  refine ⟨∫ t in Ioi (1 : ℝ), 2 * q t,
    integral_nonneg (fun t => mul_nonneg (by norm_num) (norm_nonneg _)), fun z ha hb => ?_⟩
  rw [mixedTheta_mellin_eq_integral]
  apply norm_integral_le_of_norm_le (hq.const_mul 2)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := le_of_lt ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  change ‖((t : ℂ) ^ (z - 1) + (t : ℂ) ^ (-z)) * (P.f t - P.f₀)‖ ≤ 2 * q t
  dsimp only [q]
  rw [norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  simp only [norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, neg_re, re_ofNat]
  rw [two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
    (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))

/-- Away from both poles the two elementary fractions each cost at most the
norm of the constant term. -/
theorem bounded_completed :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      2 ≤ |z.im| → ‖(Theta.mixedThetaPair K).Λ z‖ ≤ A := by
  let P := Theta.mixedThetaPair K
  obtain ⟨A, hA, H⟩ := bounded_regular K
  refine ⟨A + ‖P.f₀‖ + ‖P.g₀‖, by positivity, fun z ha hb ht => ?_⟩
  have h0 : 1 ≤ ‖z‖ := by linarith [abs_im_le_norm z]
  have h1 : 1 ≤ ‖1 - z‖ := by
    have h := abs_im_le_norm (1 - z)
    rw [sub_im, one_im, zero_sub, abs_neg] at h
    linarith
  have hq {w c : ℂ} (hw : 1 ≤ ‖w‖) : ‖(1 / w) • c‖ ≤ ‖c‖ := by
    rw [norm_smul, norm_div, norm_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ hw (norm_nonneg _))
  change ‖P.Λ z‖ ≤ _
  rw [WeakFEPair.Λ, show P.k = 1 from Theta.mixedThetaPair_k K, ofReal_one,
    show P.ε = 1 from DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (H z ha hb) (hq h0))) (hq h1))

variable {K} {g : ℂ → ℂ}

/-- Polynomial vertical growth of the pole-removed function. No zero
hypothesis is used. -/
theorem growth (hg : IsContinuation K g) :
    ∃ (A : ℝ) (n : ℕ), 0 < A ∧ ∀ z : ℂ, 1/2 < z.re → z.re < 7/2 →
      ‖g z‖ ≤ A * (1 + ‖z‖)^n := by
  apply polynomial_of_edges hg.entire (ThetaEdges.left hg) (ThetaEdges.right hg)
  obtain ⟨C,hC,H⟩ := bounded_completed K
  obtain ⟨A,hA,B,hB,F⟩ := gamma_reciprocal_strip K
  refine ⟨A * C, B, by positivity, hB, fun z ha hb ht => ?_⟩
  have h0 : z ≠ 0 := by rintro rfl; norm_num at ht
  have h1 : z ≠ 1 := by rintro rfl; norm_num at ht
  have hden : ‖z - 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num
    nlinarith
  have he : g z = meromorphicZeta g z * (z - 1) := by
    rw [meromorphicZeta, div_mul_cancel₀ _ (sub_ne_zero.mpr h1)]
  rw [he, ThetaStrip.uncomplete hg h0 h1, norm_mul, norm_mul]
  apply mul_le_mul _ hden (norm_nonneg _) (by positivity)
  exact (mul_le_mul (F z ha hb ht) (H z ha hb ht) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

end FieldTarget.PrimePairs.FieldPolynomial
#print axioms FieldTarget.PrimePairs.FieldPolynomial.bounded_regular
#print axioms FieldTarget.PrimePairs.FieldPolynomial.bounded_completed
#print axioms FieldTarget.PrimePairs.FieldPolynomial.growth

/- Removing common zeros -/
/-!
A disk estimate used to treat cancellation before applying the
logarithmic derivative bound. Common zeros are allowed. We use
Mathlib's finite canonical decomposition (S. Kebekus).
-/
noncomputable section
namespace PrimeOrb.Continuous.Disk
open Complex Function MeromorphicOn Metric Set Filter
open scoped Topology ComplexConjugate Classical
set_option maxHeartbeats 1300000
variable {f g : ℂ → ℂ} {R : ℝ}

theorem reciprocal_analytic {w : ℂ} (hw : w ∈ ball (0:ℂ) R) :
    AnalyticOnNhd ℂ (canonicalFactor R w)⁻¹ (closedBall (0:ℂ) R) := by
  intro z hz
  rw [mem_ball_zero_iff] at hw
  rw [mem_closedBall_zero_iff] at hz
  have hr := lt_of_le_of_lt (norm_nonneg _) hw
  have ne : (R:ℂ)^2 - conj w * z ≠ 0 := by
    apply sub_ne_zero.mpr
    apply ne_of_apply_ne norm
    rw [norm_mul,norm_conj,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,sq]
    exact ne_of_gt ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hw hr))
  have e : (canonicalFactor R w)⁻¹ =
      (fun z : ℂ => (R:ℂ)*(z-w)/((R:ℂ)^2-conj w*z)) := by
    ext u
    simp only [Pi.inv_apply,canonicalFactor_apply,inv_div]
  rw [e]
  exact (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) ne

def correction (f : ℂ → ℂ) (R : ℝ) : ℂ → ℂ :=
  ∏ᶠ u, (canonicalFactor R u) ^ (-divisor f (ball (0:ℂ) R) u)

theorem correction_analytic (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    AnalyticOnNhd ℂ (correction f R) (closedBall 0 R) := by
  intro z hz
  refine finprod_induction (fun h : ℂ → ℂ => AnalyticAt ℂ h z)
    analyticAt_const (fun _ _ ha hb => ha.mul hb) fun u => ?_
  by_cases hu : u ∈ ball (0:ℂ) R
  · have h : 0 ≤ divisor f (ball 0 R) u := (hf.mono ball_subset_closedBall).divisor_nonneg u
    obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le h
    rw [hn,zpow_neg,zpow_natCast,← inv_pow]
    exact (reciprocal_analytic hu z hz).pow n
  · simp only [(divisor f (ball 0 R)).apply_eq_zero_of_notMem hu,neg_zero,zpow_zero]
    exact analyticAt_const

theorem correction_norm {z : ℂ} (hz : z ∈ sphere (0:ℂ) R) :
    ‖correction f R z‖ = 1 := by
  apply norm_finprod_canonicalFactor_zpow_eq_one _ hz
  intro u hu
  by_contra h
  exact hu (by simp [(divisor f (ball 0 R)).apply_eq_zero_of_notMem h])

theorem bound {B : ℝ} (hr : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hB : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ B := by
  have h : DiffContOnCl ℂ f (ball (0:ℂ) R) := by
    refine ⟨(hf.mono ball_subset_closedBall).differentiableOn,?_⟩
    rw [closure_ball 0 hr.ne']
    exact hf.continuousOn
  rw [← frontier_ball (0:ℂ) hr.ne'] at hB
  rw [← closure_ball (0:ℂ) hr.ne']
  exact fun _ hx => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h hB hx

theorem deflate (hr : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (h0 : f 0 ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 R) ∧
      (∀ u ∈ ball (0:ℂ) R, g u ≠ 0) ∧ ‖f 0‖ ≤ ‖g 0‖ ∧
      ∀ z ∈ sphere (0:ℂ) R, ‖g z‖ = ‖f z‖ := by
  have h0r := mem_closedBall_self (x := (0:ℂ)) hr.le
  have hn : meromorphicOrderAt f 0 ≠ ⊤ := by
    rw [((hf 0 h0r).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).mpr h0]
    simp
  obtain ⟨g,D⟩ := hf.meromorphicOn.exists_canonicalDecomp fun z =>
    hf.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall (0:ℂ) R).isPreconnected h0r z.2 hn
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := by
    apply D.meromorphicNFOn.divisor_nonneg_iff_analyticOnNhd.mp
    intro z
    rw [D.divisor_eq_divisor hr]
    exact (hf.mono sphere_subset_closedBall).divisor_nonneg z
  have hc := correction_analytic hf
  have hfg (z : ℂ) (hz : z ∈ closedBall (0:ℂ) R) : f z = correction f R z * g z := by
    have hU : Preperfect (closedBall (0:ℂ) R) := by
      rw [← closure_ball 0 hr.ne']
      exact isOpen_ball.perfect_closure.preperfect
    have ha := (hc z hz).mul (hg z hz)
    have he : f =ᶠ[𝓝[≠] z] (correction f R * g) :=
      (hf z hz).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
        ha.meromorphicAt hz hU D.eventuallyEq
    exact ((hf z hz).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ha.meromorphicNFAt |>.mp he).eq_of_nhds
  refine ⟨g,hg,D.ne_zero,?_,?_⟩
  · have hc0 : ‖correction f R 0‖ ≤ 1 :=
      bound hr hc (fun _ h => (correction_norm h).le) _ h0r
    rw [hfg 0 h0r,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc0
  · intro z hz
    rw [hfg z (sphere_subset_closedBall hz),norm_mul,correction_norm hz,one_mul]


/-- Assume that f = qg, with q analytic and zero-free. Both f and g
may vanish. Only g is deflated. On the boundary the new functions
have exactly the old moduli, while neither value at the center shrinks. -/
theorem quotient_disk {q : ℂ → ℂ} {r d b B b' B' : ℝ}
    (hd : 0 < d) (hr : 0 ≤ r) (hrd : r+d < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hq : AnalyticOnNhd ℂ q (closedBall 0 R))
    (qn : ∀ z ∈ ball (0:ℂ) R, q z ≠ 0)
    (eq : ∀ z ∈ closedBall (0:ℂ) R, q z * g z = f z)
    (hb : 0 < b) (h0 : b ≤ ‖g 0‖) (hb' : 0 < b') (h0' : b' ≤ ‖f 0‖)
    (hB : ∀ z ∈ sphere (0:ℂ) R, ‖g z‖ ≤ B)
    (hB' : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ B')
    {u : ℂ} (hu : ‖u‖ ≤ r) :
    ‖logDeriv q u‖ ≤ (2*(r+d)/(R-(r+d))/d) *
      ((Real.log B'-Real.log b'+1)+(Real.log B-Real.log b+1)) := by
  have hR : 0 < R := by linarith
  have zero : (0:ℂ) ∈ closedBall 0 R := mem_closedBall_self hR.le
  obtain ⟨G,hG,hn,hc,hs⟩ := deflate hR hg (norm_pos_iff.mp (hb.trans_le h0))
  let H := q * G
  have hH : AnalyticOnNhd ℂ H (closedBall 0 R) := fun z hz => (hq z hz).mul (hG z hz)
  have hH0 : b' ≤ ‖H 0‖ := by
    rw [← eq 0 zero,norm_mul] at h0'
    rw [show H 0 = q 0 * G 0 from rfl, norm_mul]
    exact h0'.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  have hHn : ∀ z ∈ ball (0:ℂ) R, H z ≠ 0 := fun z hz => mul_ne_zero (qn z hz) (hn z hz)
  have hhB := bound hR hH (B := B') (by
    intro z hz
    change ‖q z * G z‖ ≤ _
    rw [norm_mul,hs z hz,← norm_mul,eq _ (sphere_subset_closedBall hz)]
    exact hB' _ hz)
  have hgB := bound hR hG (B := B) (fun z hz => (hs z hz).le.trans (hB z hz))
  have gh := AlpogeSuperZeta.logDeriv_le_disk_buffer hd hr hrd hb (h0.trans hc)
    (hG.mono ball_subset_closedBall).differentiableOn hn
    (fun z hz => hgB z (ball_subset_closedBall hz)) hu
  have fh := AlpogeSuperZeta.logDeriv_le_disk_buffer hd hr hrd hb' hH0
    (hH.mono ball_subset_closedBall).differentiableOn hHn
    (fun z hz => hhB z (ball_subset_closedBall hz)) hu
  have hu' := mem_ball_zero_iff.mpr (show ‖u‖ < R by linarith)
  have hu'' := ball_subset_closedBall hu'
  have id : logDeriv q u = logDeriv H u - logDeriv G u := by
    rw [show H = q * G from rfl,logDeriv_mul u (qn u hu') (hn u hu')
      (hq u hu'').differentiableAt (hG u hu'').differentiableAt,add_sub_cancel_right]
  rw [id, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add fh gh)

end PrimeOrb.Continuous.Disk
#print axioms PrimeOrb.Continuous.Disk.reciprocal_analytic
#print axioms PrimeOrb.Continuous.Disk.correction_analytic
#print axioms PrimeOrb.Continuous.Disk.correction_norm
#print axioms PrimeOrb.Continuous.Disk.bound
#print axioms PrimeOrb.Continuous.Disk.deflate
#print axioms PrimeOrb.Continuous.Disk.quotient_disk

end

/- Logarithmic derivative of the continued quotient -/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget FieldTarget.PrimePairs Filter Metric Complex
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
variable {K23 L23 : Type} [Field K23] [NumberField K23] [Field L23] [NumberField L23]
variable {f g F q : ℂ → ℂ} {β : ℝ}

/-- Analytic division on any region where the two orders agree and are finite.
The values at common zeros are defined by continuation. -/
theorem divide {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hm : ∀ z ∈ U, meromorphicOrderAt f z = meromorphicOrderAt g z)
    (hn : ∀ z ∈ U, meromorphicOrderAt g z ≠ ⊤) :
    ∃ q : ℂ → ℂ, ∀ z ∈ U, AnalyticAt ℂ q z ∧ q z ≠ 0 ∧ q z * g z = f z := by
  let q := toMeromorphicNFOn (f/g) U
  have me : MeromorphicOn (f/g) U :=
    fun z hz => (hf z hz).meromorphicAt.div (hg z hz).meromorphicAt
  refine ⟨q,fun z hz => ?_⟩
  have n := hn z hz
  have e : q =ᶠ[𝓝[≠] z] (f/g) := me.toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have hq : MeromorphicNFAt q z := meromorphicNFOn_toMeromorphicNFOn _ _ hz
  have ord : meromorphicOrderAt q z = 0 := by
    rw [meromorphicOrderAt_congr e,meromorphicOrderAt_div
      (hf z hz).meromorphicAt (hg z hz).meromorphicAt,hm z hz]
    rw [← WithTop.coe_untop₀_of_ne_top n, ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self]
    rfl
  have ha := hq.meromorphicOrderAt_nonneg_iff_analyticAt.mp ord.symm.le
  refine ⟨ha,hq.meromorphicOrderAt_eq_zero_iff.mp ord,?_⟩
  have hnz : ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 :=
    (hg z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => n (meromorphicOrderAt_eq_top_iff.mpr (h.filter_mono nhdsWithin_le_nhds)))
  have ee : (q*g) =ᶠ[𝓝[≠] z] f := by
    filter_upwards [e,hnz] with y ey ny
    rw [Pi.mul_apply,ey,Pi.div_apply,div_mul_cancel₀ _ ny]
  exact ((ha.mul (hg z hz)).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hf z hz).meromorphicNFAt |>.mp ee).eq_of_nhds


/-- Cancellation in the open strip gives an analytic nonvanishing quotient. -/
theorem continued_quotient (hf : IsContinuation L23 f) (hF : IsContinuation K23 F)
    (ho : orderMatch f F β) :
    ∃ q : ℂ → ℂ, ∀ z : ℂ, β < z.re →
      AnalyticAt ℂ q z ∧ q z ≠ 0 ∧ q z * (F z)^3 = f z := by
  let U := {z : ℂ | β < z.re}
  have hg : AnalyticOnNhd ℂ (F^3) U := fun z _ => (hF.entire.analyticAt z).pow 3
  have he (z : ℂ) (hz : z ∈ U) : meromorphicOrderAt f z = meromorphicOrderAt (F^3) z := by
    by_cases h1 : z.re < 1
    · rw [ho z hz h1, meromorphicOrderAt_pow (hF.entire.analyticAt z).meromorphicAt]
      norm_num
    · have r := le_of_not_gt h1
      rw [(hf.entire.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
          (FieldGrowth.nonzero_closed_right hf r),
        (hg z hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
          (pow_ne_zero 3 (FieldGrowth.nonzero_closed_right hF r))]
  have hn (z : ℂ) (hz : z ∈ U) : meromorphicOrderAt (F^3) z ≠ ⊤ := by
    rw [← he z hz]
    by_cases h : z = 1
    · subst z
      rw [(hf.entire.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
        hf.one_ne_zero]
      simp
    rw [← remove_one hf h]
    exact hf.order_ne_top z
  exact divide (fun z _ => hf.entire.analyticAt z) hg he hn


/-- Uniform boundary data. The polynomial growth and the center estimate
come from the historical theta and Dirichlet series arguments. -/
theorem disk_data {K : Type} [Field K] [NumberField K] (hg : IsContinuation K g) :
    ∃ C > 0, ∀ w : ℂ, ∀ R : ℝ, R < 3/2 →
      let c : ℂ := 2 + (w.im : ℂ) * I
      ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ b ≤ ‖g (c+0)‖ ∧
        (∀ v ∈ sphere (0:ℂ) R, ‖g (c+v)‖ ≤ B) ∧
        Real.log B - Real.log b + 1 ≤ C*(1+Real.log (1+|w.im|)) := by
  obtain ⟨A,n,hA,hgrowth⟩ := FieldPolynomial.growth hg
  obtain ⟨b,hb,hcenter'⟩ := FieldGrowth.center_lower hg
  let L := |Real.log (A * 5 ^ n) - Real.log b| + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L+n,by positivity,fun w R hR => ?_⟩
  let c : ℂ := 2 + (w.im : ℂ) * I
  let B := A * 5 ^ n * (1 + |w.im|) ^ n
  have hc : c.re = 2 := by simp [c, mul_re]
  refine ⟨b,B,hb,by unfold B; positivity,by simpa using hcenter' c hc,?_,?_⟩
  · have hhalf (v : ℂ) (hv : v ∈ sphere (0 : ℂ) R) : 1 / 2 < (c + v).re := by
      have hvn : ‖v‖ = R := by simpa only [Metric.mem_sphere,dist_zero_right] using hv
      have hvr := (abs_le.mp (Complex.abs_re_le_norm v)).1
      rw [add_re, hc]
      linarith
    have hupper (v : ℂ) (hv : v ∈ sphere (0 : ℂ) R) : ‖g (c+v)‖ ≤ B := by
      have hvn : ‖v‖ = R := by simpa only [Metric.mem_sphere,dist_zero_right] using hv
      have hcn : ‖c‖ ≤ 2 + |w.im| := by
        refine (norm_add_le _ _).trans ?_
        simp [Complex.norm_real, Real.norm_eq_abs]
      have hn := norm_add_le c v
      have hcomp : 1 + ‖c + v‖ ≤ 5 * (1 + |w.im|) := by
        linarith [abs_nonneg w.im]
      have hsq : (1 + ‖c + v‖) ^ n ≤ (5 * (1 + |w.im|)) ^ n :=
        pow_le_pow_left₀ (by positivity) hcomp _
      calc
        _ ≤ A * (1 + ‖c + v‖) ^ n := hgrowth _ (hhalf v hv) (by
          rw [add_re, hc]; linarith [Complex.re_le_norm v])
        _ ≤ A * (5 * (1 + |w.im|)) ^ n := mul_le_mul_of_nonneg_left hsq (by linarith)
        _ = B := by dsimp [B]; rw [mul_pow]; ring
    exact hupper
  · have hlog : Real.log B = Real.log (A * 5 ^ n) + n * Real.log (1 + |w.im|) := by
      dsimp [B]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog₀ := Real.log_nonneg (show 1 ≤ 1 + |w.im| by linarith [abs_nonneg w.im])
    rw [hlog]
    have hconst : Real.log (A * 5 ^ n) - Real.log b + 1 ≤ L :=
      add_le_add_left (le_abs_self _) _
    nlinarith [mul_nonneg hL.le hlog₀, Nat.cast_nonneg (α := ℝ) n]

/-- A logarithmic derivative bound for the quotient after cancellation.
The choice of disks follows FieldGrowth.logDeriv_strip. The estimate
is for the joint quotient, so zeros of either original function are allowed. -/
theorem joint_growth (hf : IsContinuation L23 f) (hF : IsContinuation K23 F)
    (hβ : 1/2 ≤ β)
    (hq : ∀ z : ℂ, β < z.re → AnalyticAt ℂ q z ∧ q z ≠ 0 ∧ q z * F z^3 = f z)
    {a : ℝ} (ha : β < a) (ha₁ : a ≤ 1) :
    ∃ C > 0, ∀ w : ℂ, a ≤ w.re → w.re ≤ 3/2 →
      ‖logDeriv q w‖ ≤ C * (1 + Real.log (1 + |w.im|)) := by
  obtain ⟨A,hA,sa⟩ := disk_data hf
  obtain ⟨B,hB,sb⟩ := disk_data hF
  let r := 2 - a
  let R := 2 - (a+β)/2
  let d := (R - r) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hR : R < 3 / 2 := by dsimp [R]; linarith
  have hd : 0 < d := by dsimp [d, R, r]; linarith
  have hrd : r + d < R := by dsimp [d, R, r]; linarith
  let K := 2 * (r + d) / (R - (r + d)) / d
  have hK : 0 < K :=
    div_pos (div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hr hd))
      (sub_pos.mpr hrd)) hd
  refine ⟨K * (A + 3*B), by positivity, fun w hw₁ hw₂ => ?_⟩
  let c : ℂ := 2 + (w.im : ℂ) * I
  let u := w-c
  have hc : c.re = 2 := by simp [c, mul_re]
  have hci : c.im = w.im := by simp [c, mul_im]
  have hcu : c + u = w := by dsimp [u]; ring
  have hu : ‖u‖ ≤ r := by
    have hue : u = ((w.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [u, hc]
      · simp [u, hci]
    rw [hue, Complex.norm_real, Real.norm_eq_abs, abs_le]
    dsimp only [r]
    constructor <;> linarith
  have left (v : ℂ) (hv : v ∈ closedBall (0:ℂ) R) : β < (c+v).re := by
    have hvn := mem_closedBall_zero_iff.mp hv
    have hvr := (abs_le.mp (Complex.abs_re_le_norm v)).1
    rw [add_re, hc]
    dsimp [R] at hvn
    linarith
  obtain ⟨b₁,M₁,hb₁,_,hl₁,hu₁,he₁⟩ := sa w R hR
  obtain ⟨b₂,M₂,hb₂,_,hl₂,hu₂,he₂⟩ := sb w R hR
  let G : ℂ → ℂ := fun v => F (c+v)^3
  let Q : ℂ → ℂ := fun v => q (c+v)
  have cg (v : ℂ) : AnalyticAt ℂ (fun z => c+z) v :=
    analyticAt_const.add analyticAt_id
  have ga : AnalyticOnNhd ℂ G (closedBall 0 R) := fun v _ =>
    ((hF.entire.analyticAt (c+v)).comp (cg v)).pow 3
  have qa : AnalyticOnNhd ℂ Q (closedBall 0 R) := fun v hv =>
    (hq _ (left v hv)).1.comp (cg v)
  have gl : b₂^3 ≤ ‖G 0‖ := by
    rw [show G 0 = (F (c+0))^3 from rfl,norm_pow]
    exact pow_le_pow_left₀ hb₂.le hl₂ _
  have gu (z : ℂ) (hz : z ∈ sphere (0:ℂ) R) : ‖G z‖ ≤ M₂^3 := by
    rw [show G z = (F (c+z))^3 from rfl,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hu₂ z hz) _
  have hh := Disk.quotient_disk (f := fun v => f (c+v)) hd hr hrd ga qa
    (fun z hz => (hq _ (left z (ball_subset_closedBall hz))).2.1)
    (fun z hz => (hq _ (left z hz)).2.2) (by positivity) gl hb₁ hl₁ gu hu₁ hu
  have hshift : logDeriv Q u = logDeriv q w := by
    have lt : β < (c+u).re := by rw [hcu]; linarith
    have hcomp := (hq _ lt).1.differentiableAt.hasDerivAt.comp u ((hasDerivAt_id u).const_add c)
    rw [logDeriv_apply, logDeriv_apply]
    change deriv Q u / q (c + u) = _
    rw [hcu, show deriv Q u = deriv q (c + u) * 1 from hcomp.deriv, hcu, mul_one]
  rw [hshift, Real.log_pow, Real.log_pow] at hh
  refine hh.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  push_cast
  linarith

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.divide
#print axioms PrimeOrb.Continuous.continued_quotient
#print axioms PrimeOrb.Continuous.disk_data
#print axioms PrimeOrb.Continuous.joint_growth
