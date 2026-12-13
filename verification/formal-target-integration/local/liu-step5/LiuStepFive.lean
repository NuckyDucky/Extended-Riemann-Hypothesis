import GaussianSharpMangoldt
import DedekindCenteredPrimeArea
import New.Analytic.Defs
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.NumberTheory.Chebotarev.Crossing.CrossingConstant

/-! Exact comparisons between Liu's recovered native definitions and the ERH cell inputs. -/

namespace FieldTarget.LiuStepFive

open Finset NumberField DyadicPrimeWindow
open scoped NumberField ArithmeticFunction.vonMangoldt Classical
noncomputable section

/-- A difference of consecutive Liu remainders, including its changing logarithmic center. -/
theorem roff_integer_step (F : Type) [Field F] [NumberField F] (δ : 𝓞 F) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * ((n + 1 : ℕ) : ℝ) *
      (New.Tower.Roff F δ ((n + 1 : ℕ) : ℝ) - New.Tower.Roff F δ n +
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n)) =
      ∑ j ∈ Icc 1 n, New.Tower.crossWeight F δ j := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [New.Tower.Roff, New.Tower.crossSum, Nat.floor_natCast]
  rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1),
    sum_insert (by simp), sub_self, mul_zero, zero_add]
  rw [show ∀ a b x y c : ℝ, a - x - c - (b - y - c) + (x-y) = a-b by intros; ring,
    ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sub, show ∀ a b c : ℝ, a - b - (a - c) = c - b by intros; ring]
  push_cast at hs ⊢
  field_simp
  ring

universe u
variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]

/-- The upper and lower costs of deleting higher prime powers from a reciprocal ramp. -/
theorem higher_power_ramp_bounds (N : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j ∈ Icc 1 N, 0 ≤ a j ∧ a j ≤ 1 / (j : ℝ)) :
    let R : ℝ := ∑ j ∈ Icc 1 N, if j.Prime then 0 else
      (numberFieldMangoldt K j - numberFieldMangoldt L j) * a j
    (-(Module.finrank ℚ L : ℝ) * (2 * Real.log 4) ≤ R) ∧
      R ≤ (Module.finrank ℚ K : ℝ) * (2 * Real.log 4) := by
  let H (F : Type u) [Field F] [NumberField F] :=
    ∑ j ∈ Icc 1 N, if j.Prime then 0 else numberFieldMangoldt F j * a j
  have bound (F : Type u) [Field F] [NumberField F] :
      0 ≤ H F ∧ H F ≤ (Module.finrank ℚ F : ℝ) * (2 * Real.log 4) := by
    constructor
    · exact sum_nonneg fun j hj ↦ by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (numberFieldMangoldt_rational_majorant F j).1 (ha j hj).1
    · calc
        H F ≤ (Module.finrank ℚ F : ℝ) *
            ∑ j ∈ Icc 1 N, (if j.Prime then 0 else Λ j) / (j : ℝ) := by
          rw [Finset.mul_sum]
          apply sum_le_sum
          intro j hj
          by_cases hp : j.Prime
          · simp [hp]
          · simp only [ite_eq_right hp]
            calc
              _ ≤ ((Module.finrank ℚ F : ℝ) * Λ j) * (1 / (j : ℝ)) :=
                mul_le_mul (numberFieldMangoldt_rational_majorant F j).2 (ha j hj).2
                  (ha j hj).1 (mul_nonneg (Nat.cast_nonneg _) (ArithmeticFunction.vonMangoldt_nonneg))
              _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (ArithmeticFunction.vonMangoldt.sum_Icc_nonprime_div_le_two_mul_log_four N) (Nat.cast_nonneg _)
  have diff : (∑ j ∈ Icc 1 N, if j.Prime then 0 else
      (numberFieldMangoldt K j - numberFieldMangoldt L j) * a j) = H K - H L := by
    dsimp only [H]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    split_ifs <;> ring
  dsimp only
  rw [diff]
  obtain ⟨hk0, hk⟩ := bound K
  obtain ⟨hl0, hl⟩ := bound L
  constructor <;> linarith

/-- Count the split primes in this cell above a moving threshold. -/
def splitCellSuffixCount (m k : ℕ) : ℕ :=
  ((((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely K)).filter
    (fun p ↦ k < p)).card

private theorem sum_log_eq_suffixes (S : Finset ℕ) (m : ℕ) (h : ∀ p ∈ S, p ≤ m) :
    ∑ p ∈ S, Real.log p =
      ∑ k ∈ range m, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) *
        ((S.filter (fun p ↦ k < p)).card : ℝ) := by
  let v (k : ℕ) := Real.log (k : ℝ)
  let d (k : ℕ) := v (k + 1) - v k
  have one (p : ℕ) (hp : p ∈ S) :
      v p = ∑ k ∈ range m, if k < p then d k else 0 := by
    rw [← sum_filter]
    have he : (range m).filter (fun k ↦ k < p) = range p := by
      ext k
      simp only [mem_filter, mem_range, and_iff_right_iff_imp]
      exact fun hk ↦ hk.trans_le (h p hp)
    rw [he, show (∑ k ∈ range p, d k) = v p - v 0 from Finset.sum_range_sub v p]
    simp [v]
  change (∑ p ∈ S, v p) = ∑ k ∈ range m, d k * _
  rw [sum_congr rfl one, sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- The exact signed cell is the integral, on integer thresholds, of the degree-weighted count. -/
theorem relative_cell_eq_suffix_counts (m : ℕ) :
    centeredSplitPrimeCellScore L m - centeredSplitPrimeCellScore K m =
      ∑ k ∈ range m, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) *
        ((Module.finrank ℚ K : ℝ) * splitCellSuffixCount K m k -
          (Module.finrank ℚ L : ℝ) * splitCellSuffixCount L m k) := by
  classical
  have one (F : Type u) [Field F] [NumberField F] :=
    sum_log_eq_suffixes (((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely F)) m
      (fun p hp ↦ Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1))
  unfold centeredSplitPrimeCellScore
  rw [one K, one L, sub_sub_sub_cancel_left, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  unfold splitCellSuffixCount
  ring

/-- A uniform one-sided suffix estimate suffices for the upper cell score. -/
theorem relative_cell_le_of_suffix_counts (m : ℕ) (E : ℝ)
    (h : ∀ k < m, (Module.finrank ℚ K : ℝ) * splitCellSuffixCount K m k -
          (Module.finrank ℚ L : ℝ) * splitCellSuffixCount L m k ≤ E) :
    centeredSplitPrimeCellScore L m - centeredSplitPrimeCellScore K m ≤ E * Real.log m := by
  rw [relative_cell_eq_suffix_counts]
  let v (k : ℕ) := Real.log (k : ℝ)
  calc
    _ ≤ ∑ k ∈ range m, (v (k+1) - v k) * E := by
      refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (h k (mem_range.mp hk)) ?_
      cases k with
      | zero => simp
      | succ j => exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _))
    _ = E * Real.log m := by
      rw [← sum_mul, Finset.sum_range_sub v m]
      simp [v, mul_comm]

end
end FieldTarget.LiuStepFive

#print axioms FieldTarget.LiuStepFive.roff_integer_step
#print axioms FieldTarget.LiuStepFive.higher_power_ramp_bounds
#print axioms FieldTarget.LiuStepFive.relative_cell_eq_suffix_counts
#print axioms FieldTarget.LiuStepFive.relative_cell_le_of_suffix_counts
#print axioms TauCeti.NumberField.Chebotarev.card_taggedElements_cyclic
#print axioms TauCeti.NumberField.Chebotarev.exists_prime_coprime_lt_crossingConstant
#print axioms New.Tower.idealVonMangoldt_prime_pow
