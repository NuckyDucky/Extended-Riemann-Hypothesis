import DedekindZetaZeroFree.LFunctions.Dedekind.PrimeIdealEulerProduct
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! The 3,4,1 inequality for the prime ideals of a number field.
Use the same nonnegative trigonometric polynomial as Mathlib's
Dirichlet L-series proof (NumberTheory/LSeries/Nonvanishing).
We apply it to finite ideal products, then take their limits. -/

noncomputable section
namespace FieldTarget.PrimeEdge

open Complex Filter Topology NumberField IsDedekindDomain
open DedekindZetaZeroFree.Odlyzko

theorem phase_square (v : ℂ) (hv : ‖v‖ = 1) :
    3 + 4*v.re + (v^2).re = 2*(1+v.re)^2 := by
  have h := Complex.sq_norm v
  rw [hv,Complex.normSq_apply] at h
  rw [sq v, mul_re]
  linarith only [h]

theorem log_factors {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {v : ℂ} (hv : ‖v‖ = 1) :
    0 ≤ 3*(-log (1-(a:ℂ))).re + 4*(-log (1-(a:ℂ)*v)).re +
      (-log (1-(a:ℂ)*v^2)).re := by
  have h0 : ‖(a:ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg ha]
  have h1 : ‖(a:ℂ)*v‖ < 1 := by rwa [norm_mul,hv,mul_one]
  have h2 : ‖(a:ℂ)*v^2‖ < 1 := by rwa [norm_mul,norm_pow,hv,one_pow,mul_one]
  have hs := (((hasSum_re (hasSum_taylorSeries_neg_log h0)).mul_left 3).add
    ((hasSum_re (hasSum_taylorSeries_neg_log h1)).mul_left 4)).add
      (hasSum_re (hasSum_taylorSeries_neg_log h2))
  rw [← hs.tsum_eq]
  apply tsum_nonneg
  intro k
  cases k.eq_zero_or_pos with
  | inl hk => subst k; simp
  | inr hk =>
    simp only [mul_pow, ← ofReal_pow,div_natCast_re,ofReal_re,mul_re,ofReal_im,
      zero_mul,sub_zero]
    rw [show (v^2)^k = (v^k)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]]
    have he := phase_square (v^k) (by simp [norm_pow,hv])
    have ht : 0 ≤ a^k * (3 + 4*(v^k).re + ((v^k)^2).re) / k := by
      rw [he]
      positivity
    convert ht using 1
    ring

theorem local_product {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {v : ℂ} (hv : ‖v‖ = 1) :
    1 ≤ ‖(1-(a:ℂ))⁻¹ ^ 3 * (1-(a:ℂ)*v)⁻¹ ^ 4 * (1-(a:ℂ)*v^2)⁻¹‖ := by
  have nz {u : ℂ} (hu : ‖u‖ = 1) : 1-(a:ℂ)*u ≠ 0 := by
    have h : ‖(a:ℂ)*u‖ < ‖(1:ℂ)‖ := by
      rw [norm_mul,hu,Complex.norm_of_nonneg ha,mul_one,norm_one]
      exact ha'
    exact sub_ne_zero.mpr (ne_of_apply_ne norm h.ne')
  have n0 : 1-(a:ℂ) ≠ 0 := by simpa using nz (u := 1) norm_one
  have h2 : ‖v^2‖ = 1 := by simp [norm_pow,hv]
  have h : 0 ≤ (((3:ℕ):ℂ)*(-log (1-(a:ℂ))) + ((4:ℕ):ℂ)*(-log (1-(a:ℂ)*v)) +
      (-log (1-(a:ℂ)*v^2))).re := by
    simpa only [add_re, mul_re, re_ofNat,im_ofNat,zero_mul,sub_zero,Nat.cast_ofNat]
      using log_factors ha ha' hv
  have h' := Real.one_le_exp_iff.mpr h
  rw [← Complex.norm_exp, Complex.exp_add,Complex.exp_add,Complex.exp_natCast_mul,
    Complex.exp_natCast_mul,Complex.exp_neg,Complex.exp_neg,Complex.exp_neg,
    Complex.exp_log n0,Complex.exp_log (nz hv),Complex.exp_log (nz h2)] at h'
  exact h'

theorem norm_product (n : ℕ) (hn : 1 < n) {x : ℝ} (hx : 1 < x)
    {t : ℂ} (ht : t.re = 0) :
    1 ≤ ‖localFactor n x^3 * localFactor n (x+t)^4 * localFactor n (x+2*t)‖ := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have ha : (n:ℝ)^(-x) < 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg n),inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow hn' (zero_lt_one.trans hx))
  have hv : ‖inverseNormPower n t‖ = 1 := by
    rw [norm_inverseNormPower _ (by omega),ht,neg_zero,Real.rpow_zero]
  have h := local_product (by positivity) ha hv
  rw [ofReal_cpow (Nat.cast_nonneg n) (-x),ofReal_natCast,ofReal_neg] at h
  unfold inverseNormPower at h
  unfold localFactor inverseNormPower
  rw [neg_add,cpow_add _ _ hn0,neg_add,cpow_add _ _ hn0,
    show -(2*t) = ((2:ℕ):ℂ)*(-t) by push_cast; ring, cpow_nat_mul]
  exact h

variable (K : Type) [Field K] [NumberField K]

theorem zeta_product {x : ℝ} (hx : 1 < x) {t : ℂ} (ht : t.re = 0) :
    1 ≤ ‖dedekindZeta K x ^ 3 * dedekindZeta K (x+t)^4 * dedekindZeta K (x+2*t)‖ := by
  have hx0 : 1 < (x:ℂ).re := hx
  have hx1 : 1 < ((x:ℂ)+t).re := by simpa [ht] using hx
  have hx2 : 1 < ((x:ℂ)+2*t).re := by simpa [mul_re,ht] using hx
  have h := (((dedekindZeta_primeIdeal_eulerProduct_hasProd K hx0).pow 3).mul
    ((dedekindZeta_primeIdeal_eulerProduct_hasProd K hx1).pow 4)).mul
    (dedekindZeta_primeIdeal_eulerProduct_hasProd K hx2)
  apply ge_of_tendsto h.norm
  exact .of_forall fun _ => Finset.one_le_prod₀ fun P _ =>
    norm_product _ (one_lt_primeIdealNorm K P) hx ht

theorem zeta_right {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  intro hz
  have h := zeta_product K hs (t := s-(s.re:ℂ)) (by simp)
  rw [add_sub_cancel, hz] at h
  norm_num at h

/-- A zero of the pole-removed function at 1+t would supply four
factors of x−1. Removing the pole at 1 spends only three. -/
theorem edge_point {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hm : ∀ s : ℂ, 1 < s.re → F s = (s-1)*dedekindZeta K s)
    {t : ℂ} (ht : t.re = 0) (ht0 : t ≠ 0) : F (1+t) ≠ 0 := by
  intro hz
  let L (x : ℝ) := ‖((x:ℂ)+t-1)^4 * ((x:ℂ)+2*t-1)‖
  let R (x : ℝ) := ‖((x:ℂ)-1) * (F x)^3 * (dslope F (1+t) (x+t))^4 * F (x+2*t)‖
  have hL : ContinuousAt L 1 := by unfold L; fun_prop
  have hf := hF.continuous
  have hD : ContinuousAt (fun x : ℝ => dslope F (1+t) (x+t)) 1 := by
    have hs : ContinuousAt (dslope F (1+t)) ((↑(1:ℝ):ℂ) + t) := by
      rw [ofReal_one]
      exact continuousAt_dslope_same.mpr (hF _)
    exact hs.comp (f := fun x : ℝ => (x:ℂ)+t) (show ContinuousAt (fun x : ℝ => (x:ℂ)+t) 1 by fun_prop)
  have hR : ContinuousAt R 1 := by unfold R; fun_prop
  have h : L 1 ≤ R 1 := by
    apply le_of_tendsto_of_tendsto
      (hL.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ))))
      (hR.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 1 < x at hx
    have hx1 : 1 < ((x:ℂ)+t).re := by simpa [ht] using hx
    have hx2 : 1 < ((x:ℂ)+2*t).re := by simpa [mul_re,ht] using hx
    have hd := sub_smul_dslope_of_zero hz ((x:ℂ)+t)
    rw [smul_eq_mul,add_sub_add_right_eq_sub] at hd
    let A := ((x:ℂ)+t-1)^4 * ((x:ℂ)+2*t-1)
    calc
      L x ≤ ‖A‖ * ‖dedekindZeta K x ^ 3 * dedekindZeta K (x+t)^4 *
          dedekindZeta K (x+2*t)‖ :=
        le_mul_of_one_le_right (norm_nonneg _) (zeta_product K hx ht)
      _ = R x := by
        unfold R
        rw [← norm_mul]
        apply congrArg norm
        calc
          _ = (dedekindZeta K x)^3 * (((x:ℂ)+t-1)*dedekindZeta K (x+t))^4 *
              (((x:ℂ)+2*t-1)*dedekindZeta K (x+2*t)) := by unfold A; ring
          _ = _ := by
            rw [← hm _ hx1, ← hm _ hx2, ← hd, hm x hx]
            ring
  have hl : 0 < L 1 := by
    simp only [L,ofReal_one,add_sub_cancel_left,norm_pos_iff]
    exact mul_ne_zero (pow_ne_zero 4 ht0) (mul_ne_zero two_ne_zero ht0)
  have hr : R 1 = 0 := by simp [R]
  exact hl.not_ge (h.trans hr.le)

theorem closed_right {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hm : ∀ s : ℂ, 1 < s.re → F s = (s-1)*dedekindZeta K s)
    {s : ℂ} (hs : 1 ≤ s.re) : F s ≠ 0 := by
  rcases hs.eq_or_lt with he|he
  · by_cases h : s = 1
    · subst s
      have hL : Tendsto (fun x : ℝ => F (x:ℂ)) (𝓝[>] 1) (𝓝 (F 1)) :=
        (hF 1).continuousAt.tendsto.comp
          (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have hq : F 1 = (dedekindZeta_residue K : ℂ) := by
        apply tendsto_nhds_unique hL
        apply (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr'
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hm (x:ℂ) (by simpa using hx)).symm
      rw [hq]
      exact_mod_cast dedekindZeta_residue_ne_zero K
    · have ht : (s-1).re = 0 := by simp [← he]
      simpa only [add_sub_cancel] using edge_point K hF hm ht (sub_ne_zero.mpr h)
  · have hn : s ≠ 1 := by rintro rfl; norm_num at he
    rw [hm s he]
    exact mul_ne_zero (sub_ne_zero.mpr hn) (zeta_right K he)

end FieldTarget.PrimeEdge
end
