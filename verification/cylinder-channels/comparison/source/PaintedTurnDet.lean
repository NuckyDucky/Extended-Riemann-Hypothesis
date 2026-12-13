import PaintedTurnOrder
import TurnWeights

/-!
# Oriented residue-one turns retained in a single integer determinant

All signs are read from consecutive marks of the actual path. A common
lift exists for each positive resolution. With both orientations present,
the lift is simultaneously constrained by the total prime weight, the
directional difference, and the two ordered pair counts.
-/

namespace CylinderBand.Order

open PrimeHorn CylinderBand.Twelve FieldTarget.TurnDeterminant
open scoped Classical

noncomputable section

local instance (priority := 5000) : DecidableEq (Fin 2) := instDecidableEqFin 2

variable (P : PlaceChoices) (S : Finset ℕ)

def retained : Finset ℕ := S.filter (fun p => matrixTurn P p = 1)

theorem retained_mem {p : ℕ} : p ∈ retained P S ↔ p ∈ S ∧ matrixTurn P p = 1 :=
  Finset.mem_filter

theorem retained_independent (P' : PlaceChoices) : retained P S = retained P' S := by
  ext p
  simp only [retained_mem, matrixTurn_independent P P' p]

theorem retained_side (w : ℕ → ℝ) (b : Bool) :
    (∑ p ∈ (retained P S).filter (fun p => rightTag P p = b), w p) =
      if b then orderedProduct P w S 0 1 else orderedProduct P w S 1 2 := by
  rw [orderedProduct, trajectory_eq, (totals_sort P w S).1, (totals_sort P w S).2]
  rw [Finset.sum_filter, retained, Finset.sum_filter]
  cases b
  · change _ = ∑ p ∈ S, leftAt P w p
    refine Finset.sum_congr rfl fun p _ => ?_
    cases ht : rightTag P p <;> simp [leftAt, ht, matrixTurn, matrixRowTurn_eq]
  · change _ = ∑ p ∈ S, rightAt P w p
    refine Finset.sum_congr rfl fun p _ => ?_
    cases ht : rightTag P p <;> simp [rightAt, ht, matrixTurn, matrixRowTurn_eq]

theorem retained_mass (w : ℕ → ℝ) :
    (∑ p ∈ retained P S, w p) = ∑ p ∈ S, w p * matrixTurn P p := by
  rw [retained, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ => by simp [matrixTurn, matrixRowTurn_eq]

variable {P S} (hp : ∀ p ∈ S, Nat.Prime p) (h23 : ∀ p ∈ S, 23 < p)
    (hb : Both (retained P S) (rightTag P)) {η : ℝ} (hη : 0 < η) {x : ℤ}

def Represents (P : PlaceChoices) (S : Finset ℕ) (η : ℝ) (x : ℤ) : Prop :=
  Codes (retained P S) (rightTag P) (powers density η) x

include hp in
private theorem retained_prime : ∀ p ∈ retained P S, Nat.Prime p :=
  fun p h => hp p ((retained_mem P S).mp h).1

include h23 in
private theorem retained_two : ∀ p ∈ retained P S, 2 < p :=
  fun p h => lt_trans (by norm_num) (h23 p ((retained_mem P S).mp h).1)

include hp in
theorem exists_representative (P : PlaceChoices) (η : ℝ) :
    ∃ x : ℤ, Represents P S η x ∧
      2 * |x| ≤ ∏ p ∈ retained P S, (p : ℤ) ^ powers density η p :=
  exists_code _ (retained_prime (P := P) hp) _ _

include hp in
theorem retained_dvd_det (hx : Represents P S η x) :
    (∏ p ∈ retained P S, (p : ℤ) ^ powers density η p) ∣ (rotor x).det :=
  prod_dvd_det (retained_prime hp) hx

include hp h23 hb hη in
theorem retained_lt (hx : Represents P S η x) :
    ∑ p ∈ S, primeFactor p * matrixTurn P p < 2 * η * Real.log |(x : ℝ)| := by
  rw [← retained_mass]
  exact dLog_lt (retained_prime hp) hη (retained_two h23) hb hx

include hp h23 hb hη in
theorem retained_side_le (hx : Represents P S η x) (b : Bool) :
    (if b then orderedProduct P primeFactor S 0 1 else orderedProduct P primeFactor S 1 2) ≤
        η * Real.log |((x - sign b : ℤ) : ℝ)| := by
  rw [← retained_side]
  exact weighted_side_le (retained_prime hp) hη
    (fun p h => density_nonneg (retained_prime hp p h)) (retained_two h23) hb hx b

include hp h23 hb hη in
theorem retained_both_le (hx : Represents P S η x) :
    orderedProduct P primeFactor S 0 1 ≤ η * Real.log (|(x : ℝ)| + 1) ∧
    orderedProduct P primeFactor S 1 2 ≤ η * Real.log (|(x : ℝ)| + 1) := by
  have hh := det_pos (retained_two h23) (fun p _ => powers_pos density η p) hb hx
  have hu (b : Bool) : η * Real.log |((x - sign b : ℤ) : ℝ)| ≤
      η * Real.log (|(x : ℝ)| + 1) := by
    have hne : x - sign b ≠ 0 := by
      intro hz
      rw [det_rotor, sub_eq_zero.mp hz] at hh
      cases b <;> norm_num [sign] at hh
    apply mul_le_mul_of_nonneg_left _ hη.le
    apply Real.log_le_log (abs_pos.mpr (by exact_mod_cast hne))
    rw [Int.cast_sub]
    have he : |(sign b : ℝ)| = 1 := by cases b <;> norm_num [sign]
    simpa only [he] using abs_sub (x : ℝ) (sign b : ℝ)
  exact ⟨(retained_side_le hp h23 hb hη hx true).trans (hu true),
    (retained_side_le hp h23 hb hη hx false).trans (hu false)⟩

include hp h23 hb hη in
theorem mass_add_abs_skew (hx : Represents P S η x) :
    (∑ p ∈ S, primeFactor p * matrixTurn P p) + |skew (rightTag P) S P 1| ≤
      2 * η * Real.log (|(x : ℝ)| + 1) := by
  rw [← orderedProduct_mass, ← orderedProduct_skew P S hp h23]
  obtain ⟨hr, hl⟩ := retained_both_le hp h23 hb hη hx
  rw [abs_eq_max_neg]
  rcases le_total
    (orderedProduct P primeFactor S 0 1 - orderedProduct P primeFactor S 1 2)
    (-(orderedProduct P primeFactor S 0 1 - orderedProduct P primeFactor S 1 2)) with h | h
  · rw [max_eq_right h]
    linarith only [hl]
  · rw [max_eq_left h]
    linarith only [hr]

theorem ordered_pairs_eq (P : PlaceChoices) (S : Finset ℕ) (w : ℕ → ℝ) :
    orderedProduct P w S 0 2 + trajectory P w (S.sort (· ≤ ·)).reverse 0 2 =
      orderedProduct P w S 0 1 * orderedProduct P w S 1 2 := by
  rw [orderedProduct, trajectory_eq, trajectory_eq]
  exact reverse_pairs P w _

include hp h23 hb hη in
theorem ordered_pairs_le (hx : Represents P S η x) :
    orderedProduct P primeFactor S 0 2 +
      trajectory P primeFactor (S.sort (· ≤ ·)).reverse 0 2 ≤
      (η * Real.log (|(x : ℝ)| + 1)) ^ 2 := by
  have hpos (b : Bool) :
      0 ≤ (if b then orderedProduct P primeFactor S 0 1 else orderedProduct P primeFactor S 1 2) := by
    rw [← retained_side]
    apply Finset.sum_nonneg
    intro p h
    have hpr := retained_prime hp p (Finset.mem_filter.mp h).1
    exact mul_nonneg (density_nonneg hpr) (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
  obtain ⟨hr, hl⟩ := retained_both_le hp h23 hb hη hx
  rw [ordered_pairs_eq, pow_two]
  exact mul_le_mul hr hl (hpos false) ((hpos true).trans hr)

end
end CylinderBand.Order

#print axioms CylinderBand.Order.retained_mem
#print axioms CylinderBand.Order.retained_independent
#print axioms CylinderBand.Order.retained_side
#print axioms CylinderBand.Order.retained_mass
#print axioms CylinderBand.Order.exists_representative
#print axioms CylinderBand.Order.retained_dvd_det
#print axioms CylinderBand.Order.retained_lt
#print axioms CylinderBand.Order.retained_side_le
#print axioms CylinderBand.Order.retained_both_le
#print axioms CylinderBand.Order.mass_add_abs_skew
#print axioms CylinderBand.Order.ordered_pairs_eq
#print axioms CylinderBand.Order.ordered_pairs_le
