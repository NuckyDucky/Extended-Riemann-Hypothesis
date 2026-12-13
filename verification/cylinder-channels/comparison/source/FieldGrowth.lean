import FieldTarget
import GaussianLogDerivativeDisk
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind

namespace FieldTarget.PrimePairs.FieldGrowth

open ArtinPrimitiveRootsConjecture Complex Metric Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Arith Artin.Dedekind
open scoped Topology
attribute [local instance] Thesis.assemblyStepLTheory

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

theorem right_nonzero (hRH : DedekindZetaRH K) (hg : IsContinuation K g)
    {s : ℂ} (hs : 1/2 < s.re) : g s ≠ 0 := by
  by_cases h : s = 1
  · exact h.symm ▸ hg.one_ne_zero
  by_cases h1 : s.re < 1
  · have hZ : IsDedekindZeta K (meromorphicZeta g) :=
      ⟨fun _ hz => (hg.analyticAt hz).differentiableAt.differentiableWithinAt,
        fun _ hz => hg.meromorphicZeta_eq hz⟩
    exact fun hz => hs.ne' (hRH _ hZ s (by linarith) h1 ((meromorphicZeta_zero_iff h).mpr hz))
  have ho := Primes.hecke_residue (1 : CFT.Hecke K) (le_of_not_gt h1)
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


theorem logDeriv_strip (hRH : DedekindZetaRH K) (hg : IsContinuation K g)
    (growth : ∃ (A : ℝ) (n : ℕ), 0 < A ∧ ∀ z : ℂ, 1/2 < z.re → z.re < 7/2 →
      ‖g z‖ ≤ A * (1 + ‖z‖)^n)
    {a : ℝ} (ha : 1/2 < a) (ha₁ : a ≤ 1) :
    ∃ C > 0, ∀ w : ℂ, a ≤ w.re → w.re ≤ 4 - a →
      ‖logDeriv g w‖ ≤ C * (1 + Real.log (1 + |w.im|)) := by
  obtain ⟨A, n, hA, hgrowth⟩ := growth
  obtain ⟨b, hb, hcenter'⟩ := center_lower hg
  let r := 2 - a
  let R := (r + 3 / 2) / 2
  let d := (R - r) / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hR : R < 3 / 2 := by dsimp [R, r]; linarith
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
  have hhalf (v : ℂ) (hv : v ∈ ball (0 : ℂ) R) : 1 / 2 < (c + v).re := by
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
      _ ≤ A * (1 + ‖c + v‖) ^ n := hgrowth _ (hhalf v hv) (by
        rw [add_re, hc]; linarith [Complex.re_le_norm v])
      _ ≤ A * (5 * (1 + |w.im|)) ^ n := mul_le_mul_of_nonneg_left hsq (by linarith)
      _ = B := by dsimp [B]; rw [mul_pow]; ring
  have hcenter : b ≤ ‖f 0‖ := by
    simpa only [f, add_zero] using hcenter' c hc
  have hbound := AlpogeSuperZeta.logDeriv_le_disk_buffer hd hr hrd hb hcenter
    hfd.differentiableOn (fun v hv => right_nonzero hRH hg (hhalf v hv)) hupper hu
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

end FieldTarget.PrimePairs.FieldGrowth
#print axioms FieldTarget.PrimePairs.FieldGrowth.right_nonzero
#print axioms FieldTarget.PrimePairs.FieldGrowth.center_lower
#print axioms FieldTarget.PrimePairs.FieldGrowth.logDeriv_strip
