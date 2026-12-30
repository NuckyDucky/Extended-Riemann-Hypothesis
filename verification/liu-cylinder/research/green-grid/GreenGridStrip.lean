import GreenGridContour
import SplitPrefix

/-! Restricted-strip versions of FieldGrowth.logDeriv_strip and SplitPrefix.
The disk is narrowed before estimating the logarithmic derivative. -/
noncomputable section
namespace GreenGrid
open FieldTarget FieldTarget.PrimePairs SplitPrefix
open ArtinPrimitiveRootsConjecture CylinderBand.Mellin Complex Filter DyadicPrimeWindow Metric
open OAI.NumberTheory.ExtendedRiemannHypothesis SuperZetaResearch.RationalShortPerron
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

theorem logDeriv_strip {β : ℝ} (hβ : 1/2 ≤ β)
    (nz : ∀ ⦃z : ℂ⦄, β < z.re → g z ≠ 0) (hg : IsContinuation K g)
    (growth : ∃ (A : ℝ) (n : ℕ), 0 < A ∧ ∀ z : ℂ, 1/2 < z.re → z.re < 7/2 →
      ‖g z‖ ≤ A * (1 + ‖z‖)^n)
    {a : ℝ} (ha : β < a) (ha₁ : a ≤ 1) :
    ∃ C > 0, ∀ w : ℂ, a ≤ w.re → w.re ≤ 4 - a →
      ‖logDeriv g w‖ ≤ C * (1 + Real.log (1 + |w.im|)) := by
  obtain ⟨A, n, hA, hgrowth⟩ := growth
  obtain ⟨b, hb, hcenter'⟩ := FieldGrowth.center_lower hg
  let r := 2 - a
  let R := (r + (2 - β)) / 2
  let d := (R - r) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hR : R < 3 / 2 := by dsimp [R, r]; linarith
  have hdist : R < 2 - β := by dsimp [R, r]; linarith
  have hd : 0 < d := by dsimp [d, R, r]; linarith
  have hrd : r + d < R := by dsimp [d, R, r]; linarith
  let K := 2 * (r + d) / (R - (r + d)) / d
  have hK : 0 < K :=
    div_pos (div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hr hd))
      (sub_pos.mpr hrd)) hd
  let L := |Real.log (A * 5 ^ n) - Real.log b| + 1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨K * (L + n), by positivity, fun w hw₁ hw₂ => ?_⟩
  let c : ℂ := 2 + (w.im : ℂ) * I
  let f : ℂ → ℂ := fun u => g (c + u)
  let u := w - c
  let B := A * 5 ^ n * (1 + |w.im|) ^ n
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
  have hfd : Differentiable ℂ f :=
    (hg.entire).comp (differentiable_id.const_add c)
  have hhalf (v : ℂ) (hv : v ∈ ball (0 : ℂ) R) : β < (c + v).re := by
    have hvn := mem_ball_zero_iff.mp hv
    have hvr := (abs_le.mp (Complex.abs_re_le_norm v)).1
    rw [add_re, hc]
    linarith
  have hupper (v : ℂ) (hv : v ∈ ball (0 : ℂ) R) : ‖f v‖ ≤ B := by
    have hvn := mem_ball_zero_iff.mp hv
    have hcn : ‖c‖ ≤ 2 + |w.im| := by
      refine (norm_add_le _ _).trans ?_
      simp [Complex.norm_real, Real.norm_eq_abs]
    have hn := norm_add_le c v
    have hcomp : 1 + ‖c + v‖ ≤ 5 * (1 + |w.im|) := by
      linarith [abs_nonneg w.im]
    have hsq : (1 + ‖c + v‖) ^ n ≤ (5 * (1 + |w.im|)) ^ n :=
      pow_le_pow_left₀ (by positivity) hcomp _
    calc
      _ ≤ A * (1 + ‖c + v‖) ^ n := hgrowth _ (hβ.trans_lt (hhalf v hv)) (by
        rw [add_re, hc]; linarith [Complex.re_le_norm v])
      _ ≤ A * (5 * (1 + |w.im|)) ^ n := mul_le_mul_of_nonneg_left hsq (by linarith)
      _ = B := by dsimp [B]; rw [mul_pow]; ring
  have hcenter : b ≤ ‖f 0‖ := by
    simpa only [f, add_zero] using hcenter' c hc
  have hbound := AlpogeSuperZeta.logDeriv_le_disk_buffer hd hr hrd hb hcenter
    hfd.differentiableOn (fun v hv => nz (hhalf v hv)) hupper hu
  have hshift : logDeriv f u = logDeriv g w := by
    have hd := (hg.entire (c + u)).hasDerivAt
    have hcomp := hd.comp u ((hasDerivAt_id u).const_add c)
    rw [logDeriv_apply, logDeriv_apply]
    change deriv f u / g (c + u) = _
    rw [hcu, show deriv f u = deriv g (c + u) * 1 from hcomp.deriv, hcu, mul_one]
  rw [hshift] at hbound
  have hlog : Real.log B = Real.log (A * 5 ^ n) + n * Real.log (1 + |w.im|) := by
    dsimp [B]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlog₀ := Real.log_nonneg (show 1 ≤ 1 + |w.im| by linarith [abs_nonneg w.im])
  change ‖logDeriv g w‖ ≤ K * _ at hbound
  refine hbound.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  rw [hlog]
  have hconst : Real.log (A * 5 ^ n) - Real.log b + 1 ≤ L :=
    add_le_add_left (le_abs_self _) _
  nlinarith [mul_nonneg hL.le hlog₀, Nat.cast_nonneg (α := ℝ) n]

variable [IsGalois ℚ K]
variable {β : ℝ} (hβ : 1/2 ≤ β) (hb : β < 1)
    (nz : ∀ ⦃z : ℂ⦄, β < z.re → g z ≠ 0) (hg : IsContinuation K g)
    (growth : ∃ (A : ℝ) (n : ℕ), 0 < A ∧ ∀ z : ℂ, 1/2 < z.re → z.re < 7/2 →
      ‖g z‖ ≤ A * (1 + ‖z‖)^n)

include hβ hb nz hg growth in
theorem strip_data : Contour.Data β (splitPrimeCoefficients K) (regular K g) := by
  refine ⟨hβ, fun _ hz => (splitPrime_hasSum K hz).LSeriesSummable, ?_, ?_, ?_⟩
  · intro z hz
    have he : NumberField.dedekindZeta K =ᶠ[𝓝 z] meromorphicZeta g := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hz)]
        with w hw using (hg.meromorphicZeta_eq hw).symm
    have hne : z ≠ 1 := by rintro rfl; simp at hz
    have hlin : HasDerivAt (fun w : ℂ => w - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have hlog : logDeriv (NumberField.dedekindZeta K) z = logDeriv g z - 1 / (z - 1) := by
      rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply]
      change logDeriv (g / (fun w : ℂ => w - 1)) z = _
      rw [logDeriv_div (g := fun w : ℂ => w - 1) z
        (nz (by linarith)) (sub_ne_zero.mpr hne)
        (hg.entire z) hlin.differentiableAt, logDeriv_apply (fun w : ℂ => w - 1), hlin.deriv]
    rw [(splitPrime_hasSum K hz).LSeries_eq, hlog, regular]
    ring
  · intro z hz
    have hA := hg.entire.analyticAt z
    exact (hA.deriv.div hA (nz hz)).neg.sub
      (splitCorrection_analytic K z (hβ.trans_lt hz))
  · intro a ha ha₁
    obtain ⟨A,hA,hlog⟩ := logDeriv_strip hβ nz hg growth ha ha₁
    obtain ⟨B,hB,hcorr⟩ := splitCorrection_bound K (hβ.trans_lt ha)
    refine ⟨A + B, by positivity, fun z hl hr => ?_⟩
    have hG : 1 ≤ 1 + Real.log (1 + |z.im|) :=
      le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg _)))
    rw [regular, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((hcorr z hl).trans
      (le_mul_of_one_le_right hB hG)))
    rw [norm_neg]
    exact hlog z hl (by linarith)

include hβ hb nz hg growth in
theorem mass_bound {t : ℝ} (ht : β < t) (ht₁ : t < 1) :
    ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m → |mass K m - m| ≤ C * (m : ℝ)^t := by
  obtain ⟨C,hC,hpre⟩ := Contour.strictPrefix_main_term (strip_data hβ hb nz hg growth) ht ht₁
  refine ⟨C * 2^t + 1, by positivity, fun m hm => ?_⟩
  have hx := hpre ((m+1 : ℕ) : ℝ) (by exact_mod_cast (show 2 ≤ m+1 by omega))
  rw [prefix_eq K m, ← ofReal_sub, norm_real, Real.norm_eq_abs] at hx
  have ht₀ : 0 ≤ t := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hle : ((m+1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast (show m+1 ≤ 2*m by omega)
  have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle ht₀) hC
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hp
  rw [abs_le] at hx ⊢
  push_cast at hx hp
  constructor <;> linarith [Real.one_le_rpow hm' ht₀]

include hβ hb nz hg growth in
theorem score_bound (ε : ℝ) (hε : β < 1/2+ε) (hε' : ε < 1/2) :
    ∃ C ≥ 0, ∃ M : ℕ, ∀ m ≥ M,
      |centeredSplitPrimeCellScore K m| ≤ C * (m:ℝ)^(1/2+ε) := by
  obtain ⟨C,hC,hpre⟩ := mass_bound hβ hb nz hg growth (t := 1/2+ε) (by linarith) (by linarith)
  refine ⟨C+C, by positivity, 2, fun m hm => ?_⟩
  rw [cell_eq, add_mul]
  refine (abs_sub _ _).trans (add_le_add ((hpre (m/2) (by omega)).trans ?_) (hpre m (by omega)))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.div_le_self m 2) (by linarith)) hC

#print axioms logDeriv_strip
#print axioms strip_data
#print axioms mass_bound
#print axioms score_bound
end GreenGrid
