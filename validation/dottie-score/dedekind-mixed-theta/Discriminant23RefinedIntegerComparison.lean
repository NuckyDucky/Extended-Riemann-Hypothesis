import Discriminant23RefinedCoefficientError
import Height58IntegerTrace.Arithmetic
import DedekindDiscriminant23Height58RefinedDisk

namespace FieldTarget

open Finset

noncomputable section

set_option exponentiation.threshold 1024

private theorem height58Grid_pos : 0 < height58RefinedTaylorDenominator := by
  norm_num [height58RefinedTaylorDenominator]

private theorem norm_height58_block_rounding (trace : Fin 128 → Fin 24 → GaussPanelTrace)
    (base : Bool) (g : Fin 32) (k : ℕ) :
    ‖gaussianScaled (refinedTracedBlockNumerator trace (height58IntegerClass base) g k)
        (refinedCoefficientDenominator k) -
      gaussianScaled (height58RoundedBlock trace base g k) height58RefinedTaylorDenominator‖ ≤
      2 / (height58RefinedTaylorDenominator : ℝ) := by
  let a := refinedTracedBlockNumerator trace (height58IntegerClass base) g k
  let d := refinedCoefficientDenominator k
  let s := height58RefinedTaylorDenominator
  have h := norm_gaussianFloorDiv_error ((s : GaussianInt) * a)
    (refinedCoefficientDenominator_pos k) height58Grid_pos
  have hScale : gaussianScaled ((s : GaussianInt) * a) (s * d) = gaussianScaled a d := by
    simp only [gaussianScaled, GaussianInt.toComplex_mul, map_natCast, Nat.cast_mul]
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast height58Grid_pos.ne'
    exact mul_div_mul_left _ _ hs'
  rw [hScale] at h
  exact h

private theorem gaussianScaled_finite_sum {ι : Type*} [Fintype ι] (f : ι → GaussianInt) (s : ℕ) :
    gaussianScaled (∑ i, f i) s = ∑ i, gaussianScaled (f i) s := by
  simp only [gaussianScaled, map_sum, sum_div]

private theorem height58_roundedSum_error {trace : Fin 128 → Fin 24 → GaussPanelTrace}
    {blocks : Fin 32 → Bool → ℕ → GaussianInt}
    (hTrace : ∀ p i, trace p i = refinedPanelTrace p i)
    (base : Bool) (k : ℕ) (hBlock : ∀ g, blocks g base k = height58RoundedBlock trace base g k) :
    ‖gaussianScaled (refinedCoefficientNumerator (height58IntegerClass base) k)
        (refinedCoefficientDenominator k) -
      gaussianScaled (height58RoundedSum blocks base k) height58RefinedTaylorDenominator‖ ≤
      32 * (2 / (height58RefinedTaylorDenominator : ℝ)) := by
  rw [refinedCoefficientNumerator_eq_blocks hTrace, height58RoundedSum, gaussianScaled_finite_sum,
    gaussianScaled_finite_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans
    (b := ∑ _g : Fin 32, 2 / (height58RefinedTaylorDenominator : ℝ)) (Finset.sum_le_sum ?_) ?_)
  · intro g _
    rw [hBlock g]
    exact norm_height58_block_rounding trace base g k
  · simp

private theorem height58_roundedSum_saved_error {blocks : Fin 32 → Bool → ℕ → GaussianInt}
    {base : Bool} {k : ℕ} (h : Height58RefinedIntegerCheck blocks base k) :
    ‖gaussianScaled (height58RoundedSum blocks base k) height58RefinedTaylorDenominator -
      gaussianScaled (height58RefinedTaylorNumerator base k) height58RefinedTaylorDenominator‖ ≤
      1 / 10 ^ 52 := by
  have hCompare := norm_gaussianScaled_le_of_l1
    (d := height58RefinedTaylorDenominator) (p := 1) (q := 10 ^ 52)
    height58Grid_pos (by norm_num) (by simpa only [Height58RefinedIntegerCheck, mul_one] using h)
  simpa only [gaussianScaled, GaussianInt.toComplex_sub, sub_div, Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat] using hCompare

/-- An independently generated trace and block list may supply the witnesses.
The integer equalities and comparison are the only computational premises. -/
theorem height58_refined_coefficients_of_integer_checks
    {trace : Fin 128 → Fin 24 → GaussPanelTrace}
    {blocks : Fin 32 → Bool → ℕ → GaussianInt}
    (hTrace : ∀ p i, trace p i = refinedPanelTrace p i)
    (hBlock : ∀ (g : Fin 32) (base : Bool) (k : Fin 48),
      blocks g base k = height58RoundedBlock trace base g k)
    (hCheck : ∀ (base : Bool) (k : Fin 48), Height58RefinedIntegerCheck blocks base k) :
    Height58RefinedCoefficientsEnclosed := by
  intro base k hk
  have hb : |(height58IntegerClass base : ℝ)| ≤ 2 := by cases base <;> norm_num [height58IntegerClass]
  have hExact := discriminant23_refinedCoefficient_approximation hb k
  have hClass : (height58IntegerClass base : ℝ) = height58RefinedCombination base := by
    cases base <;> norm_num [height58IntegerClass, height58RefinedCombination]
  rw [hClass] at hExact
  have hRound := height58_roundedSum_error hTrace base k (fun g ↦ hBlock g base ⟨k, hk⟩)
  have hSave := height58_roundedSum_saved_error (hCheck base ⟨k, hk⟩)
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hExact
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hRound hSave)))
  exact h.trans (by norm_num [height58RefinedTaylorDenominator])

#print axioms height58_refined_coefficients_of_integer_checks

end
end FieldTarget
