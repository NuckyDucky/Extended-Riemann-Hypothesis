import TriangularPairs

namespace FieldTarget.PrimePairs
open Finset Filter Real
open scoped Classical
noncomputable section

private theorem cutoff_sum (T : ℕ) :
    (∑ H ∈ range T, (H:ℝ)/4) = (T:ℝ)*((T:ℝ)-1)/8 := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- A single admissible cutoff with its own left endpoint. A quadratic estimate
on discarded short bands suffices, without any sign hypothesis on the marks. -/
theorem varying_near_selection (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (T M : ℕ) (U : ℕ → ℝ) (V : ℝ)
    (hu : ∀ H ∈ range T, 0 ≤ U H) (hv : ∀ H ∈ range T, U H ≤ V) (hmono : Monotone U)
    (_hM : 1 ≤ M) (hT : 4 ≤ T)
    (hsmall : 64*(M:ℝ)^2*(1+(degreeSum K L*V)^2*V) ≤ (T:ℝ)^2) :
    ∃ H ∈ range T, M ≤ H ∧ farIntegral (weight K L) H (U H) V ≤
      (∑ m ∈ cells (U H) V, mass (U H) V m * (score (weight K L) m)^2) + (H:ℝ)/4 := by
  let S (H : ℕ) := ∑ m ∈ cells (U H) V, mass (U H) V m * (score (weight K L) m)^2
  let f (H : ℕ) := S H - farIntegral (weight K L) H (U H) V
  let P := (degreeSum K L*V)^2*V
  have hv0 : 0 ≤ V := (hu 0 (mem_range.mpr (by omega))).trans (hv 0 (mem_range.mpr (by omega)))
  have hp : 0 ≤ P := mul_nonneg (sq_nonneg _) hv0
  have hs : 0 ≤ ∑ H ∈ range T, f H := varying_near_nonneg (weight K L) T U V hu hv hmono
  by_contra! hbad
  have hb (H : ℕ) (hH : H ∈ range T) :
      f H + (H:ℝ)/4 ≤ if H < M then 2*(M:ℝ)*(1+P) else 0 := by
    split
    · next h =>
      have hb := (le_abs_self (f H)).trans (band_window K L H (hu H hH) (hv H hH))
      have hcast : (H:ℝ)+1 ≤ M := by exact_mod_cast h
      have he : f H ≤ 2*(M:ℝ)*P := by
        refine hb.trans ?_
        unfold P
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
          (sub_le_self _ (hu H hH)) (sub_nonneg.mpr (hv H hH)) (by positivity)
      linarith only [he,hcast, Nat.cast_nonneg (α := ℝ) M]
    · next h =>
      have hf := hbad H hH (le_of_not_gt h)
      change S H + (H:ℝ)/4 < _ at hf
      unfold f
      linarith only [hf]
  have hi := sum_le_sum hb
  rw [sum_add_distrib, cutoff_sum, ← sum_filter, sum_const, nsmul_eq_mul] at hi
  have hcard : ((range T).filter (fun H => H < M)).card ≤ M := by
    refine le_trans ?_ (card_range M).le
    exact card_le_card (fun H hH => mem_range.mpr (mem_filter.mp hH).2)
  have hle := hi.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hcard) (by positivity))
  have ht : (4:ℝ) ≤ T := by exact_mod_cast hT
  change 64*(M:ℝ)^2*(1+P) ≤ (T:ℝ)^2 at hsmall
  linarith only [hle,hs,hsmall,ht,mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg (α := ℝ) T)]

end
end FieldTarget.PrimePairs
#print axioms FieldTarget.PrimePairs.varying_near_selection

