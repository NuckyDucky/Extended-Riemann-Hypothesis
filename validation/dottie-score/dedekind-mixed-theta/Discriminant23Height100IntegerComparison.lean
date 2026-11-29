import Height100IntegerTrace.Arithmetic
import DedekindDiscriminant23Height100ExactDisk

namespace FieldTarget

open Finset

noncomputable section

set_option exponentiation.threshold 1024

private theorem saved_denominator_pos : 0 < height100TaylorDenominator := by
  norm_num [height100TaylorDenominator]

private theorem norm_block_sum_error {trace : Fin 64 → Fin 96 → GaussPanelTrace}
    {blocks : Fin 32 → Bool → ℕ → GaussianInt}
    (hTrace : ∀ p i, trace p i = height100TrueTrace p.val i)
    (base : Bool) (k : ℕ) (hBlock : ∀ g, blocks g base k = height100RoundedBlock trace base g k) :
    ‖gaussianScaled (height100IntegerCoefficientNumerator (height100ClassInteger base) k)
        (height100IntegerCoefficientDenominator k) -
      gaussianScaled (height100RoundedSum blocks base k) height100TaylorDenominator‖ ≤
      32 * (2 / (height100TaylorDenominator : ℝ)) := by
  have h := norm_sum_gaussianFloorDiv_error (height100IntegerCoefficientDenominator_pos k)
    saved_denominator_pos (fun g : Fin 32 ↦ height100TracedBlockNumerator trace (height100ClassInteger base) g k)
  rw [height100IntegerCoefficientNumerator_eq_blocks hTrace]
  simpa only [height100RoundedSum, hBlock, height100RoundedBlock, Fintype.card_fin, Nat.cast_ofNat]
    using h

private theorem norm_saved_sum_error {blocks : Fin 32 → Bool → ℕ → GaussianInt}
    {base : Bool} {k : ℕ} (h : Height100IntegerComparison blocks base k) :
    ‖gaussianScaled (height100RoundedSum blocks base k) height100TaylorDenominator -
      gaussianScaled (height100TaylorNumerator base k) height100TaylorDenominator‖ ≤
      1 / 10 ^ 74 := by
  have hCompare := norm_gaussianScaled_le_of_l1
    (d := height100TaylorDenominator) (p := 1) (q := 10 ^ 74)
    saved_denominator_pos (by norm_num) (by simpa only [Height100IntegerComparison, mul_one] using h)
  simpa only [gaussianScaled, GaussianInt.toComplex_sub, sub_div, Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat] using hCompare

theorem height100_coefficients_of_integer_checks
    {trace : Fin 64 → Fin 96 → GaussPanelTrace}
    {blocks : Fin 32 → Bool → ℕ → GaussianInt}
    (hTrace : ∀ p i, trace p i = height100TrueTrace p.val i)
    (hBlock : ∀ (g : Fin 32) (base : Bool) (k : Fin 64),
      blocks g base k = height100RoundedBlock trace base g k)
    (hCheck : ∀ (base : Bool) (k : Fin 64), Height100IntegerComparison blocks base k) :
    Height100TaylorCoefficientsEnclosed := by
  intro base k hk
  have hb : |(height100ClassInteger base : ℝ)| ≤ 2 := by
    cases base <;> norm_num [height100ClassInteger]
  have hExact := height100_integer_coefficient_error (height100ClassInteger base) hb k
  have hClass : (height100ClassInteger base : ℝ) = height100Combination base := by
    cases base <;> norm_num [height100ClassInteger, height100Combination]
  rw [hClass] at hExact
  have hRound := norm_block_sum_error hTrace base k (fun g ↦ hBlock g base ⟨k, hk⟩)
  have hSave := norm_saved_sum_error (hCheck base ⟨k, hk⟩)
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hExact
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hRound hSave)))
  exact h.trans (by norm_num [height100TaylorDenominator])

#print axioms height100_coefficients_of_integer_checks

end
end FieldTarget
