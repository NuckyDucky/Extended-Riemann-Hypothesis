import Mathlib

/-!
A comparison of natural numbers at X = 16 n². No computation of
a real logarithm is needed for the comparison. The logarithms below
explain its relation to the analytic thresholds.
-/
noncomputable section

namespace FieldTarget.ShortWindow
open Finset Real

def splitProduct (s : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ s, p ^ (16*n^2 - p)

def weightedLog (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ s, ((16*n^2 - p : ℕ) : ℝ) * Real.log p

def ProductPass (s : Finset ℕ) (n : ℕ) : Prop :=
  splitProduct s n ^ 3 * n ^ (64*n^5) < (n+1) ^ (64*n^5)

theorem log_splitProduct {s : Finset ℕ} (hs : ∀ p ∈ s, 0 < p) (n : ℕ) :
    Real.log (splitProduct s n) = weightedLog s n := by
  unfold splitProduct weightedLog
  rw [Nat.cast_prod, Real.log_prod]
  · apply sum_congr rfl
    intro p _
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have := hs p hp
    positivity

theorem product_iff_log {s : Finset ℕ} (hs : ∀ p ∈ s, 0 < p) {n : ℕ} (hn : 0 < n) :
    ProductPass s n ↔ 3 * weightedLog s n <
        64 * (n:ℝ)^5 * Real.log (1+(n:ℝ)⁻¹) := by
  have hP : 0 < splitProduct s n := prod_pos (fun p h => pow_pos (hs p h) _)
  unfold ProductPass
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, ← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, log_splitProduct hs]
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [show 1 + (n:ℝ)⁻¹ = ((n:ℝ)+1)/n by field_simp,
    Real.log_div (by positivity) h0.ne']
  push_cast
  constructor <;> intro h <;> linarith only [h]

theorem log_edge {x : ℝ} (hx : 0 < x) :
    x⁻¹ - x⁻¹^2 / 2 ≤ Real.log (1+x⁻¹) ∧ Real.log (1+x⁻¹) ≤ x⁻¹ := by
  constructor
  · have h := sum_le_hasSum ({0} : Finset ℕ)
      (fun k _ => by positivity) (Real.hasSum_log_one_add_inv hx)
    simp only [sum_singleton, Nat.cast_zero, mul_zero, zero_add, div_one, pow_one] at h
    refine le_trans ?_ h
    field_simp
    nlinarith
  · simpa using Real.log_le_sub_one_of_pos (show 0 < 1+x⁻¹ by positivity)

/-- A strict triangle pass at X = 16 n² implies the integer comparison. -/
theorem product_of_triangle {s : Finset ℕ} (hs : ∀ p ∈ s, 0 < p) {n : ℕ} (hn : 0 < n)
    (h : weightedLog s n < (16*(n:ℝ)^2)^2/12 - (4*(n:ℝ))^3/6) :
    ProductPass s n := by
  rw [product_iff_log hs hn]
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (log_edge hx).1
    (by positivity : 0 ≤ 64*(n:ℝ)^5))
  field_simp
  linarith only [h]

/-- Passing forces the integrated, unshifted prime discrepancy to be negative. -/
theorem below_main_of_product {s : Finset ℕ} (hs : ∀ p ∈ s, 0 < p) {n : ℕ} (hn : 0 < n)
    (h : ProductPass s n) : weightedLog s n < (16*(n:ℝ)^2)^2/12 := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have h' := ((product_iff_log hs hn).mp h).trans_le
    (mul_le_mul_of_nonneg_left (log_edge hx).2 (by positivity : 0 ≤ 64*(n:ℝ)^5))
  field_simp at h'
  linarith only [h']

end FieldTarget.ShortWindow
