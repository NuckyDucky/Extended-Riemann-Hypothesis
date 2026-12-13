import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds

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
