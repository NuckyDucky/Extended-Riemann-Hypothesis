import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
Logarithmic differentiation of Euler products on their half-plane of
absolute convergence. Compare the ideal prime-power construction in
AxiomMath/erh-totally-real, PrimeError.lean at c578e9b1.
-/

namespace EulerFactorLogDerivative

open Filter
open scoped Topology
noncomputable section

variable {ι : Type*}

def term (q : ι → ℕ) (a : ι → ℂ) (i : ι) (s : ℂ) : ℂ :=
  a i * (q i : ℂ) ^ (-s)

def factor (q : ι → ℕ) (a : ι → ℂ) (i : ι) (s : ℂ) : ℂ :=
  (1 - term q a i s)⁻¹

/-- The contribution at the `(j+1)`st power of the local norm. -/
def powerTerm (q : ι → ℕ) (a : ι → ℂ) (s : ℂ) (ij : ι × ℕ) : ℂ :=
  -(Real.log (q ij.1) : ℂ) * term q a ij.1 s ^ (ij.2 + 1)

private theorem norm_term_le {q : ι → ℕ} {a : ι → ℂ}
    {i : ι} (hq : 1 < q i) (ha : ‖a i‖ ≤ 1)
    {s : ℂ} {σ : ℝ} (hs : σ ≤ s.re) :
    ‖term q a i s‖ ≤ (q i : ℝ) ^ (-σ) := by
  rw [term, norm_mul, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans hq), Complex.neg_re]
  calc
    _ ≤ 1 * (q i : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ (q i : ℝ) ^ (-σ) := by
      rw [one_mul]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.le) (neg_le_neg hs)

private theorem rpow_neg_le_half {q : ℕ} (hq : 1 < q) {σ : ℝ} (hσ : 1 ≤ σ) :
    (q : ℝ) ^ (-σ) ≤ 1 / 2 := by
  calc
    _ ≤ (q : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.le) (neg_le_neg hσ)
    _ = (q : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast hq)

private theorem term_hasDerivAt {q : ι → ℕ} (a : ι → ℂ) {i : ι}
    (hq : 1 < q i) (s : ℂ) :
    HasDerivAt (term q a i) (-(Real.log (q i) : ℂ) * term q a i s) s := by
  have hq₀ : (q i : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  have h := (((hasDerivAt_id s).neg).const_cpow (c := (q i : ℂ)) (Or.inl hq₀)).const_mul (a i)
  have hlog : Complex.log (q i : ℂ) = (Real.log (q i) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using
      (Complex.ofReal_log (x := (q i : ℝ)) (by positivity)).symm
  change HasDerivAt (term q a i)
    (a i * ((q i : ℂ) ^ (-s) * Complex.log (q i : ℂ) * (-1))) s at h
  rw [hlog] at h
  convert h using 1
  unfold term
  ring

private theorem denominator_ne_zero {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) : 1 - v ≠ 0 := by
  intro hz
  have : v = 1 := (sub_eq_zero.mp hz).symm
  rw [this, norm_one] at hv
  norm_num at hv

private theorem factor_logDeriv {q : ι → ℕ} {a : ι → ℂ} {i : ι}
    (hq : 1 < q i) {s : ℂ} (hv : ‖term q a i s‖ ≤ 1 / 2) :
    logDeriv (factor q a i) s =
      -(Real.log (q i) : ℂ) * term q a i s / (1 - term q a i s) := by
  have hne := denominator_ne_zero hv
  have h := ((term_hasDerivAt a hq s).const_sub 1).inv hne
  have hd : deriv (factor q a i) s =
      -(-(-(Real.log (q i) : ℂ) * term q a i s)) / (1 - term q a i s) ^ 2 := h.deriv
  rw [logDeriv_apply, hd, factor]
  field_simp

private theorem log_mul_rpow_le {q : ℕ} (hq : 1 < q)
    {σ ε : ℝ} (hε : 0 < ε) :
    Real.log q * (q : ℝ) ^ (-(σ + ε)) ≤ (1 / ε) * (q : ℝ) ^ (-σ) := by
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast zero_lt_one.trans hq
  have hlog : Real.log q ≤ (q : ℝ) ^ ε / ε := by
    apply (le_div_iff₀ hε).2
    rw [Real.rpow_def_of_pos hq₀, mul_comm (Real.log _) ε]
    exact (lt_add_one _).le.trans (Real.add_one_le_exp _)
  calc
    _ ≤ ((q : ℝ) ^ ε / ε) * (q : ℝ) ^ (-(σ + ε)) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = (1 / ε) * ((q : ℝ) ^ ε * (q : ℝ) ^ (-(σ + ε))) := by ring
    _ = _ := by rw [← Real.rpow_add hq₀, show ε + -(σ + ε) = -σ by ring]

theorem summable_norm_powerTerm
    (q : ι → ℕ) (a : ι → ℂ) (hq : ∀ i, 1 < q i) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hNorm : ∀ σ : ℝ, 1 < σ → Summable (fun i => (q i : ℝ) ^ (-σ)))
    {s : ℂ} (hs : 1 < s.re) : Summable (fun ij => ‖powerTerm q a s ij‖) := by
  let σ : ℝ := (1 + s.re) / 2
  let ε : ℝ := s.re - σ
  have hσ : 1 < σ := by dsimp [σ]; linarith
  have hε : 0 < ε := by dsimp [ε, σ]; linarith
  let c (i : ι) : ℝ := (1 / ε) * (q i : ℝ) ^ (-σ)
  have hc (i) : 0 ≤ c i := by dsimp [c]; positivity
  have hHalf := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  have hsum : Summable (fun ij : ι × ℕ => c ij.1 * (1 / 2 : ℝ) ^ ij.2) := by
    refine (summable_prod_of_nonneg (fun ij => mul_nonneg (hc ij.1) (by positivity))).2 ⟨?_, ?_⟩
    · intro i
      exact hHalf.mul_left (c i)
    · simp only [hHalf.tsum_mul_left]
      exact ((hNorm σ hσ).mul_left (1 / ε)).mul_right _
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  rintro ⟨i, j⟩
  have hlog : 0 ≤ Real.log (q i : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hq i).le)
  have hfirst : ‖term q a i s‖ ≤ (q i : ℝ) ^ (-s.re) := norm_term_le (hq i) (ha i) le_rfl
  have hr : Real.log (q i : ℝ) * ‖term q a i s‖ ≤ c i := by
    refine (mul_le_mul_of_nonneg_left hfirst hlog).trans ?_
    have heq : σ + ε = s.re := by dsimp [ε]; ring
    simpa only [heq, c] using log_mul_rpow_le (hq i) (σ := σ) hε
  have hb := hfirst.trans (rpow_neg_le_half (hq i) hs.le)
  rw [powerTerm, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlog, norm_pow,
    pow_succ', ← mul_assoc]
  exact mul_le_mul hr (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity) (hc i)

theorem ne_zero_and_hasSum_logDeriv
    (q : ι → ℕ) (a : ι → ℂ) (hq : ∀ i, 1 < q i) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hNorm : ∀ σ : ℝ, 1 < σ → Summable (fun i => (q i : ℝ) ^ (-σ)))
    (F : ℂ → ℂ)
    (hEuler : ∀ z : ℂ, 1 < z.re → HasProd (fun i => factor q a i z) (F z))
    {s : ℂ} (hs : 1 < s.re) :
    F s ≠ 0 ∧ HasSum (powerTerm q a s) (logDeriv F s) := by
  let σ : ℝ := (1 + s.re) / 2
  have hσ : 1 < σ := by dsimp [σ]; linarith
  have hsσ : σ < s.re := by dsimp [σ]; linarith
  let U : Set ℂ := {z | σ < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hbound (i) (z) (hz : z ∈ U) : ‖term q a i z‖ ≤ 1 / 2 :=
    (norm_term_le (hq i) (ha i) hz.le).trans (rpow_neg_le_half (hq i) hσ.le)
  have hd (i) : DifferentiableOn ℂ (factor q a i) U := by
    intro z hz
    exact (((term_hasDerivAt a (hq i) z).const_sub 1).inv
      (denominator_ne_zero (hbound i z hz))).differentiableAt.differentiableWithinAt
  have hdif (i) (z) (hz : z ∈ U) :
      ‖factor q a i z - 1‖ ≤ 2 * (q i : ℝ) ^ (-σ) := by
    have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - term q a i z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (term q a i z)
      rw [norm_one] at h
      linarith [hbound i z hz]
    rw [show factor q a i z - 1 = term q a i z / (1 - term q a i z) by
      unfold factor
      field_simp [denominator_ne_zero (hbound i z hz)]
      ring, norm_div]
    calc
      _ ≤ (q i : ℝ) ^ (-σ) / (1 / 2) :=
        div_le_div₀ (by positivity : 0 ≤ (q i : ℝ) ^ (-σ))
          (norm_term_le (hq i) (ha i) hz.le) (by norm_num) hden
      _ = _ := by ring
  have hOne (i) (z : ℂ) : 1 + (factor q a i z - 1) = factor q a i z := by ring
  have hUniform : MultipliableLocallyUniformlyOn (factor q a) U := by
    have h := Summable.multipliableLocallyUniformlyOn_one_add
      (f := fun i z => factor q a i z - 1) hU ((hNorm σ hσ).mul_left 2)
      (Eventually.of_forall hdif) (fun i => (hd i).continuousOn.sub continuousOn_const)
    simpa only [hOne] using h
  have hAbs := (summable_norm_powerTerm q a hq ha hNorm hs).of_norm
  have hGeom (i) : HasSum (fun j => powerTerm q a s (i, j)) (logDeriv (factor q a i) s) := by
    rw [factor_logDeriv (hq i) (hbound i s hsσ)]
    have hr : ‖term q a i s‖ < 1 := (hbound i s hsσ).trans_lt (by norm_num)
    have h := (hasSum_geometric_of_norm_lt_one hr).mul_left
      (-(Real.log (q i) : ℂ) * term q a i s)
    rw [← div_eq_mul_inv] at h
    exact h.congr_fun (fun j => by simp only [powerTerm, _root_.pow_succ', mul_assoc])
  have hLogSum : Summable (fun i => logDeriv (factor q a i) s) :=
    hAbs.prod.congr (fun i => (hGeom i).tsum_eq)
  have hFactor (i) : factor q a i s ≠ 0 := inv_ne_zero (denominator_ne_zero (hbound i s hsσ))
  have hProd : ∏' i, factor q a i s ≠ 0 := by
    have h :=
      tprod_one_add_ne_zero_of_summable (f := fun i => factor q a i s - 1)
        (fun i => by simpa only [hOne] using hFactor i)
        (((hNorm σ hσ).mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun i => hdif i s hsσ))
    simpa only [hOne] using h
  have he : F =ᶠ[𝓝 s] (fun z => ∏' i, factor q a i z) := by
    filter_upwards [hU.mem_nhds hsσ] with z hz
    exact (hEuler z (hσ.trans hz)).tprod_eq.symm
  have hDeriv := logDeriv_tprod_eq_tsum hU hsσ hFactor hd hLogSum hUniform hProd
  have hValue : (∑' ij, powerTerm q a s ij) = logDeriv F s := by
    rw [hAbs.tsum_prod, (logDeriv_congr_nhds he).eq_of_nhds, hDeriv]
    exact tsum_congr (fun i => (hGeom i).tsum_eq)
  exact ⟨(hEuler s hs).tprod_eq ▸ hProd, hValue ▸ hAbs.hasSum⟩

#print axioms summable_norm_powerTerm
#print axioms ne_zero_and_hasSum_logDeriv

end
end EulerFactorLogDerivative
