module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Liu's interval-and-tent Mellin multiplier

This module isolates the analytic multiplier in Baiying Liu, *An alternative proof of the
extended Riemann hypothesis for Dedekind zeta functions*, Section 21.5, equation (103),
page 167 of the 171-page manuscript dated 2026-12-14:

  ((exp (b*z) - 1) / z) * (sinh (z/2) / (z/2))^2.

The displayed quotients are used away from `z = 0`.  All statements about nonvanishing
use `z.re != 0`, so the totalized value at zero does not enter.  We prove analyticity
away from zero, nonvanishing off the imaginary axis, and transport of a nonzero
principal part under multiplication and division by the nonvanishing factor.
The coordinate specializations use `z = s - 1` from
equation (103) and the repository's doubled coordinate `z = 2*w - 1`.

These statements isolate an analytic interface shared by the repository's Gaussian
multiplier argument.  They do not assume or assert the paper's prime-sum estimate,
Mellin integral identity, or ERH conclusion.
-/

@[expose] public section

namespace ERH.ExternalResearch.LiuDirectComparison

open Complex Filter
open scoped Topology

noncomputable section

/-- The transform factor for the interval `(-b, 0]`, at nonzero arguments. -/
def intervalMultiplier (b : ℝ) (z : ℂ) : ℂ :=
  (Complex.exp ((b : ℂ) * z) - 1) / z

/-- The transform factor for the triangular kernel, at nonzero arguments. -/
def tentMultiplier (z : ℂ) : ℂ :=
  (Complex.sinh (z / 2) / (z / 2)) ^ 2

/-- The product of the two transform factors displayed in Liu's equation (103). -/
def mellinMultiplier (b : ℝ) (z : ℂ) : ℂ :=
  intervalMultiplier b z * tentMultiplier z

theorem mellinMultiplier_formula (b : ℝ) (z : ℂ) :
    mellinMultiplier b z =
      ((Complex.exp ((b : ℂ) * z) - 1) / z) *
        (Complex.sinh (z / 2) / (z / 2)) ^ 2 := rfl

/-- The norm of the exponential detects a nonzero real part. -/
theorem exp_sub_one_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    Complex.exp z - 1 ≠ 0 := by
  intro h
  have he : Complex.exp z = 1 := sub_eq_zero.mp h
  have hr : Real.exp z.re = 1 := by
    simpa only [Complex.norm_exp, norm_one] using congrArg norm he
  exact hz ((Real.exp_eq_one_iff z.re).mp hr)

/-- A zero of the hyperbolic sine has zero real part. -/
theorem sinh_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    Complex.sinh z ≠ 0 := by
  intro h
  have hd := Complex.two_sinh z
  rw [h, mul_zero] at hd
  have he : Complex.exp z = Complex.exp (-z) := sub_eq_zero.mp hd.symm
  have hr := Complex.norm_exp_eq_iff_re_eq.mp (congrArg norm he)
  simp only [Complex.neg_re] at hr
  exact hz (by linarith)

theorem intervalMultiplier_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : z.re ≠ 0) : intervalMultiplier b z ≠ 0 := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have hbre : ((b : ℂ) * z).re ≠ 0 := by
    rw [Complex.re_ofReal_mul]
    exact mul_ne_zero hb.ne' hz
  exact div_ne_zero (exp_sub_one_ne_zero_of_re_ne_zero hbre) hz0

theorem tentMultiplier_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    tentMultiplier z ≠ 0 := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have hh : (z / 2).re ≠ 0 := by
    simpa only [Complex.div_ofNat_re] using
      (div_ne_zero hz (by norm_num : (2 : ℝ) ≠ 0))
  exact pow_ne_zero _
    (div_ne_zero (sinh_ne_zero_of_re_ne_zero hh)
      (div_ne_zero hz0 (by norm_num)))

theorem mellinMultiplier_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : z.re ≠ 0) : mellinMultiplier b z ≠ 0 :=
  mul_ne_zero (intervalMultiplier_ne_zero hb hz) (tentMultiplier_ne_zero hz)

theorem intervalMultiplier_analyticAt (b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (intervalMultiplier b) z := by
  have hlin : AnalyticAt ℂ (fun w : ℂ => (b : ℂ) * w) z :=
    analyticAt_const.mul analyticAt_id
  exact (hlin.cexp'.sub analyticAt_const).div analyticAt_id hz

theorem tentMultiplier_analyticAt {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ tentMultiplier z := by
  have hhalf : AnalyticAt ℂ (fun w : ℂ => w / 2) z :=
    analyticAt_id.div_const
  exact ((Complex.analyticAt_sinh.comp hhalf).div hhalf
    (div_ne_zero hz (by norm_num))).pow 2

theorem mellinMultiplier_analyticAt (b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (mellinMultiplier b) z :=
  (intervalMultiplier_analyticAt b hz).mul (tentMultiplier_analyticAt hz)

theorem mellinMultiplier_inverse_analyticAt {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : z.re ≠ 0) :
    AnalyticAt ℂ (fun w => (mellinMultiplier b w)⁻¹) z :=
  (mellinMultiplier_analyticAt b (fun h => hz (by simp [h]))).inv
    (mellinMultiplier_ne_zero hb hz)

/-- An analytic multiplier nonzero at a pole preserves its nonzero residue.
This is the general form of the repository's Gaussian principal-part calculation. -/
theorem analytic_multiplier_preserves_principal_part
    {M F R Q : ℂ → ℂ} {ρ c : ℂ}
    (hM : AnalyticAt ℂ M ρ) (hM0 : M ρ ≠ 0) (hc : c ≠ 0)
    (hR : AnalyticAt ℂ R ρ) (hQ : AnalyticAt ℂ Q ρ)
    (hLoc : ∀ᶠ s in 𝓝[≠] ρ, F s = c / (s - ρ) + R s) :
    c * M ρ ≠ 0 ∧ ∃ W : ℂ → ℂ, AnalyticAt ℂ W ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ,
        M s * F s - Q s = (c * M ρ) / (s - ρ) + W s := by
  have hD : AnalyticAt ℂ (dslope M ρ) ρ := by
    obtain ⟨p, hp⟩ := hM
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  refine ⟨mul_ne_zero hc hM0,
    fun s => dslope M ρ s * c + M s * R s - Q s,
    ((hD.mul analyticAt_const).add (hM.mul hR)).sub hQ, ?_⟩
  filter_upwards [hLoc, self_mem_nhdsWithin] with s hs hne
  change s ≠ ρ at hne
  rw [hs, dslope_of_ne _ hne, slope_def_field]
  ring

/-- The converse principal-part transfer uses the analytic inverse of the multiplier. -/
theorem analytic_multiplier_removes_principal_part
    {M F R Q : ℂ → ℂ} {ρ c : ℂ}
    (hM : AnalyticAt ℂ M ρ) (hM0 : M ρ ≠ 0) (hc : c ≠ 0)
    (hR : AnalyticAt ℂ R ρ) (hQ : AnalyticAt ℂ Q ρ)
    (hLoc : ∀ᶠ s in 𝓝[≠] ρ, M s * F s - Q s = c / (s - ρ) + R s) :
    c / M ρ ≠ 0 ∧ ∃ W : ℂ → ℂ, AnalyticAt ℂ W ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, F s = (c / M ρ) / (s - ρ) + W s := by
  let I : ℂ → ℂ := fun s => (M s)⁻¹
  have hI : AnalyticAt ℂ I ρ := hM.inv hM0
  have hD : AnalyticAt ℂ (dslope I ρ) ρ := by
    obtain ⟨p, hp⟩ := hI
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have hnear : ∀ᶠ s in 𝓝[≠] ρ, M s ≠ 0 :=
    (hM.continuousAt.eventually_ne hM0).filter_mono nhdsWithin_le_nhds
  refine ⟨div_ne_zero hc hM0,
    fun s => dslope I ρ s * c + I s * (R s + Q s),
    (hD.mul analyticAt_const).add (hI.mul (hR.add hQ)), ?_⟩
  filter_upwards [hLoc, hnear, self_mem_nhdsWithin] with s hs hMs hne
  change s ≠ ρ at hne
  have hf : F s = (c / (s - ρ) + R s + Q s) / M s := by
    apply (eq_div_iff hMs).2
    rw [mul_comm]
    exact sub_eq_iff_eq_add.mp hs
  rw [hf, dslope_of_ne _ hne, slope_def_field]
  dsimp only [I]
  ring

theorem mellinMultiplier_preserves_principal_part
    {b : ℝ} (hb : 0 < b) {F R Q : ℂ → ℂ} {ρ c : ℂ}
    (hρ : ρ.re ≠ 0) (hc : c ≠ 0)
    (hR : AnalyticAt ℂ R ρ) (hQ : AnalyticAt ℂ Q ρ)
    (hLoc : ∀ᶠ s in 𝓝[≠] ρ, F s = c / (s - ρ) + R s) :
    c * mellinMultiplier b ρ ≠ 0 ∧
      ∃ W : ℂ → ℂ, AnalyticAt ℂ W ρ ∧ ∀ᶠ s in 𝓝[≠] ρ,
        mellinMultiplier b s * F s - Q s =
          (c * mellinMultiplier b ρ) / (s - ρ) + W s :=
  analytic_multiplier_preserves_principal_part
    (mellinMultiplier_analyticAt b (fun h => hρ (by simp [h])))
    (mellinMultiplier_ne_zero hb hρ) hc hR hQ hLoc

theorem mellinMultiplier_removes_principal_part
    {b : ℝ} (hb : 0 < b) {F R Q : ℂ → ℂ} {ρ c : ℂ}
    (hρ : ρ.re ≠ 0) (hc : c ≠ 0)
    (hR : AnalyticAt ℂ R ρ) (hQ : AnalyticAt ℂ Q ρ)
    (hLoc : ∀ᶠ s in 𝓝[≠] ρ,
      mellinMultiplier b s * F s - Q s = c / (s - ρ) + R s) :
    c / mellinMultiplier b ρ ≠ 0 ∧
      ∃ W : ℂ → ℂ, AnalyticAt ℂ W ρ ∧ ∀ᶠ s in 𝓝[≠] ρ,
        F s = (c / mellinMultiplier b ρ) / (s - ρ) + W s :=
  analytic_multiplier_removes_principal_part
    (mellinMultiplier_analyticAt b (fun h => hρ (by simp [h])))
    (mellinMultiplier_ne_zero hb hρ) hc hR hQ hLoc

/-- Liu's multiplier expressed at the standard zeta argument `s`, so `z = s - 1`. -/
def standardMultiplier (b : ℝ) (s : ℂ) : ℂ := mellinMultiplier b (s - 1)

theorem standardMultiplier_formula (b : ℝ) (s : ℂ) :
    standardMultiplier b s =
      ((Complex.exp ((b : ℂ) * (s - 1)) - 1) / (s - 1)) *
        (Complex.sinh ((s - 1) / 2) / ((s - 1) / 2)) ^ 2 := rfl

theorem standardMultiplier_analyticAt (b : ℝ) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (standardMultiplier b) s :=
  (mellinMultiplier_analyticAt b (sub_ne_zero.mpr hs)).comp
    (f := fun w : ℂ => w - 1) (x := s) (analyticAt_id.sub analyticAt_const)

theorem standardMultiplier_ne_zero {b : ℝ} (hb : 0 < b) {s : ℂ}
    (hs : s.re ≠ 1) : standardMultiplier b s ≠ 0 := by
  apply mellinMultiplier_ne_zero hb
  simpa only [Complex.sub_re, Complex.one_re] using sub_ne_zero.mpr hs

theorem standardMultiplier_ne_zero_on_strip {b : ℝ} (hb : 0 < b) {s : ℂ}
    (_hlo : (1 / 2 : ℝ) < s.re) (hhi : s.re < 1) :
    standardMultiplier b s ≠ 0 :=
  standardMultiplier_ne_zero hb hhi.ne

/-- A pole in the right half of the critical strip is retained at the same standard
coordinate after multiplication by the interval-and-tent transform. -/
theorem standardMultiplier_preserves_principal_part
    {b : ℝ} (hb : 0 < b) {F R Q : ℂ → ℂ} {ρ c : ℂ}
    (hρ : ρ.re ≠ 1) (hc : c ≠ 0)
    (hR : AnalyticAt ℂ R ρ) (hQ : AnalyticAt ℂ Q ρ)
    (hLoc : ∀ᶠ s in 𝓝[≠] ρ, F s = c / (s - ρ) + R s) :
    c * standardMultiplier b ρ ≠ 0 ∧
      ∃ W : ℂ → ℂ, AnalyticAt ℂ W ρ ∧ ∀ᶠ s in 𝓝[≠] ρ,
        standardMultiplier b s * F s - Q s =
          (c * standardMultiplier b ρ) / (s - ρ) + W s :=
  analytic_multiplier_preserves_principal_part
    (standardMultiplier_analyticAt b (fun h => hρ (by simp [h])))
    (standardMultiplier_ne_zero hb hρ) hc hR hQ hLoc

theorem standardMultiplier_removes_principal_part
    {b : ℝ} (hb : 0 < b) {F R Q : ℂ → ℂ} {ρ c : ℂ}
    (hρ : ρ.re ≠ 1) (hc : c ≠ 0)
    (hR : AnalyticAt ℂ R ρ) (hQ : AnalyticAt ℂ Q ρ)
    (hLoc : ∀ᶠ s in 𝓝[≠] ρ,
      standardMultiplier b s * F s - Q s = c / (s - ρ) + R s) :
    c / standardMultiplier b ρ ≠ 0 ∧
      ∃ W : ℂ → ℂ, AnalyticAt ℂ W ρ ∧ ∀ᶠ s in 𝓝[≠] ρ,
        F s = (c / standardMultiplier b ρ) / (s - ρ) + W s :=
  analytic_multiplier_removes_principal_part
    (standardMultiplier_analyticAt b (fun h => hρ (by simp [h])))
    (standardMultiplier_ne_zero hb hρ) hc hR hQ hLoc

/-- The same transform at the repository's doubled spectral coordinate: `s = 2*w`. -/
def doubledMultiplier (b : ℝ) (w : ℂ) : ℂ := standardMultiplier b (2 * w)

theorem doubledMultiplier_formula (b : ℝ) (w : ℂ) :
    doubledMultiplier b w =
      ((Complex.exp ((b : ℂ) * (2 * w - 1)) - 1) / (2 * w - 1)) *
        (Complex.sinh ((2 * w - 1) / 2) / ((2 * w - 1) / 2)) ^ 2 := rfl

theorem doubledMultiplier_ne_zero {b : ℝ} (hb : 0 < b) {w : ℂ}
    (hw : w.re ≠ 1 / 2) : doubledMultiplier b w ≠ 0 := by
  apply standardMultiplier_ne_zero hb
  intro he
  have hr : (2 : ℝ) * w.re = 1 := by
    simpa only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] using he
  exact hw (by linarith)

theorem doubledMultiplier_analyticAt (b : ℝ) {w : ℂ} (hw : 2 * w ≠ 1) :
    AnalyticAt ℂ (doubledMultiplier b) w :=
  (standardMultiplier_analyticAt b hw).comp (analyticAt_const.mul analyticAt_id)

/-- The right half of the standard critical strip becomes `1/4 < re w < 1/2`
under `s = 2*w`; neither smoothing factor vanishes there. -/
theorem doubledMultiplier_ne_zero_on_strip {b : ℝ} (hb : 0 < b) {w : ℂ}
    (_hlo : (1 / 4 : ℝ) < w.re) (hhi : w.re < 1 / 2) :
    doubledMultiplier b w ≠ 0 :=
  doubledMultiplier_ne_zero hb hhi.ne

end
end ERH.ExternalResearch.LiuDirectComparison

#print axioms ERH.ExternalResearch.LiuDirectComparison.mellinMultiplier_formula
#print axioms ERH.ExternalResearch.LiuDirectComparison.exp_sub_one_ne_zero_of_re_ne_zero
#print axioms ERH.ExternalResearch.LiuDirectComparison.sinh_ne_zero_of_re_ne_zero
#print axioms ERH.ExternalResearch.LiuDirectComparison.intervalMultiplier_ne_zero
#print axioms ERH.ExternalResearch.LiuDirectComparison.tentMultiplier_ne_zero
#print axioms ERH.ExternalResearch.LiuDirectComparison.mellinMultiplier_ne_zero
#print axioms ERH.ExternalResearch.LiuDirectComparison.intervalMultiplier_analyticAt
#print axioms ERH.ExternalResearch.LiuDirectComparison.tentMultiplier_analyticAt
#print axioms ERH.ExternalResearch.LiuDirectComparison.mellinMultiplier_analyticAt
#print axioms ERH.ExternalResearch.LiuDirectComparison.mellinMultiplier_inverse_analyticAt
#print axioms ERH.ExternalResearch.LiuDirectComparison.analytic_multiplier_preserves_principal_part
#print axioms ERH.ExternalResearch.LiuDirectComparison.analytic_multiplier_removes_principal_part
#print axioms ERH.ExternalResearch.LiuDirectComparison.mellinMultiplier_preserves_principal_part
#print axioms ERH.ExternalResearch.LiuDirectComparison.mellinMultiplier_removes_principal_part
#print axioms ERH.ExternalResearch.LiuDirectComparison.standardMultiplier_formula
#print axioms ERH.ExternalResearch.LiuDirectComparison.standardMultiplier_analyticAt
#print axioms ERH.ExternalResearch.LiuDirectComparison.standardMultiplier_ne_zero
#print axioms ERH.ExternalResearch.LiuDirectComparison.standardMultiplier_ne_zero_on_strip
#print axioms ERH.ExternalResearch.LiuDirectComparison.standardMultiplier_preserves_principal_part
#print axioms ERH.ExternalResearch.LiuDirectComparison.standardMultiplier_removes_principal_part
#print axioms ERH.ExternalResearch.LiuDirectComparison.doubledMultiplier_formula
#print axioms ERH.ExternalResearch.LiuDirectComparison.doubledMultiplier_ne_zero
#print axioms ERH.ExternalResearch.LiuDirectComparison.doubledMultiplier_analyticAt
#print axioms ERH.ExternalResearch.LiuDirectComparison.doubledMultiplier_ne_zero_on_strip
