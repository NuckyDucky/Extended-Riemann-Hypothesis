import TurnDeterminant
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet

/-!
# Rounding nonnegative prime weights into retained exponents

One extra power keeps every prime visible, including at coarse precision.
The logarithmic cost changes by at most η times the sum of the prime logs.
This treats arbitrary nonnegative coefficients, including (p−1)/p².
-/

namespace FieldTarget.TurnDeterminant

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
noncomputable section

def density (p : ℕ) : ℝ := ((p : ℝ) - 1) / (p : ℝ) ^ 2

theorem density_dLog (p : Nat.Primes) : density p.val * Real.log p.val = dLog p := rfl

theorem density_nonneg {p : ℕ} (hp : Nat.Prime p) : 0 ≤ density p := by
  have h : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  exact div_nonneg (sub_nonneg.mpr h) (sq_nonneg _)

def powers (w : ℕ → ℝ) (η : ℝ) (p : ℕ) : ℕ := ⌊w p / η⌋₊ + 1

theorem powers_pos (w : ℕ → ℝ) (η : ℝ) (p : ℕ) : 0 < powers w η p :=
  Nat.succ_pos _

def rounded (S : Finset ℕ) (w : ℕ → ℝ) (η : ℝ) :=
  η * (∑ p ∈ S, (powers w η p : ℝ) * Real.log p)

variable {w : ℕ → ℝ} {η : ℝ} {p : ℕ}

theorem powers_bounds (hη : 0 < η) (hw : 0 ≤ w p) :
    w p < η * powers w η p ∧ η * powers w η p ≤ w p + η := by
  have hlo := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (w p / η))
  have hhi := (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg hw hη.le))
  unfold powers
  push_cast
  constructor <;> linarith

variable (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (hη : 0 < η) (hw : ∀ p ∈ S, 0 ≤ w p)

include hp hη hw in
theorem rounded_bounds :
    (∑ p ∈ S, w p * Real.log p) ≤ rounded S w η ∧
    rounded S w η ≤ (∑ p ∈ S, w p * Real.log p) + η * (∑ p ∈ S, Real.log p) := by
  have hl : ∀ p ∈ S, 0 ≤ Real.log p := fun p h =>
    Real.log_nonneg (by exact_mod_cast (hp p h).one_lt.le)
  unfold rounded
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor <;> apply Finset.sum_le_sum <;> intro p h
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (powers_bounds hη (hw p h)).1.le (hl p h)
  · rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (powers_bounds hη (hw p h)).2 (hl p h)

include hp hw in
theorem exists_precision {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      (∑ p ∈ S, w p * Real.log p) ≤ rounded S w η ∧
      rounded S w η < (∑ p ∈ S, w p * Real.log p) + δ := by
  let L := ∑ p ∈ S, Real.log p
  have hL : 0 ≤ L := Finset.sum_nonneg fun p h =>
    Real.log_nonneg (by exact_mod_cast (hp p h).one_lt.le)
  let t := δ / (L + 1)
  have ht : 0 < t := div_pos hδ (by linarith)
  obtain ⟨hl, hu⟩ := rounded_bounds S hp ht hw
  refine ⟨t, ht, hl, hu.trans_lt (add_lt_add_right ?_ _)⟩
  calc
    t * L < t * (L + 1) := mul_lt_mul_of_pos_left (by linarith) ht
    _ = δ := div_mul_cancel₀ _ (by linarith)

variable {S} {tag : ℕ → Bool} {x : ℤ}
    (h2 : ∀ p ∈ S, 2 < p) (hb : Both S tag)

include hp hη h2 hb in
theorem rounded_lt (hx : Codes S tag (powers w η) x) :
    rounded S w η < 2 * η * Real.log |(x : ℝ)| := by
  unfold rounded
  have h := log_lower hp h2 (fun p _ => powers_pos w η p) hb hx
  have hm := mul_lt_mul_of_pos_left h hη
  linarith only [hm]

include hp hη h2 hb hw in
theorem weighted_lt (hx : Codes S tag (powers w η) x) :
    ∑ p ∈ S, w p * Real.log p < 2 * η * Real.log |(x : ℝ)| :=
  (rounded_bounds S hp hη hw).1.trans_lt (rounded_lt hp hη h2 hb hx)

include hp hη h2 hb hw in
theorem weighted_side_le (hx : Codes S tag (powers w η) x) (b : Bool) :
    (∑ p ∈ S.filter (fun p => tag p = b), w p * Real.log p) ≤
      η * Real.log |((x - sign b : ℤ) : ℝ)| := by
  let T := S.filter (fun p => tag p = b)
  have ht : ∀ p ∈ T, Nat.Prime p := fun p h => hp p (Finset.mem_filter.mp h).1
  have hne : x - sign b ≠ 0 := by
    have hh := det_pos h2 (fun p _ => powers_pos w η p) hb hx
    intro hz
    rw [det_rotor, sub_eq_zero.mp hz] at hh
    cases b <;> norm_num [sign] at hh
  have hd : ∀ p ∈ T, (p : ℤ) ^ powers w η p ∣ x - sign b := by
    intro p h
    obtain ⟨hs, ht'⟩ := Finset.mem_filter.mp h
    rw [← ht']
    exact hx p hs
  have h := DeterminantBudget.weighted_log_le T ht (powers w η) hne hd
  exact (rounded_bounds T ht hη (fun p h' => hw p (Finset.mem_filter.mp h').1)).1.trans
    (mul_le_mul_of_nonneg_left h hη.le)

include hp hη h2 hb in
theorem dLog_lt (hx : Codes S tag (powers density η) x) :
    ∑ p ∈ S, density p * Real.log p < 2 * η * Real.log |(x : ℝ)| :=
  weighted_lt hp hη (fun p h => density_nonneg (hp p h)) h2 hb hx

end
end FieldTarget.TurnDeterminant

#print axioms FieldTarget.TurnDeterminant.density_dLog
#print axioms FieldTarget.TurnDeterminant.density_nonneg
#print axioms FieldTarget.TurnDeterminant.powers_pos
#print axioms FieldTarget.TurnDeterminant.powers_bounds
#print axioms FieldTarget.TurnDeterminant.rounded_bounds
#print axioms FieldTarget.TurnDeterminant.exists_precision
#print axioms FieldTarget.TurnDeterminant.rounded_lt
#print axioms FieldTarget.TurnDeterminant.weighted_lt
#print axioms FieldTarget.TurnDeterminant.weighted_side_le
#print axioms FieldTarget.TurnDeterminant.dLog_lt
