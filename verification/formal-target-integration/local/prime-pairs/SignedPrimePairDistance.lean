import SignedPrimePairArea

/-! A degree-independent row count removes every pair at bounded separation.
The separation can grow exponentially in the starting log coordinate. -/

namespace FieldTarget.PrimePairs
open DyadicPrimeWindow Finset Filter
open scoped Classical Asymptotics
open private clippedLogEndpoint from DyadicCellArea
noncomputable section

def near (H p q : ℕ) : Prop := p ≤ q+H ∧ q ≤ p+H

def distant (a : ℕ → ℝ) (H m : ℕ) : ℝ :=
  ∑ p ∈ shell m, ∑ q ∈ (shell m).filter (fun q => ¬ near H p q), a p * a q

def farIntegral (a : ℕ → ℝ) (H : ℕ) (U V : ℝ) : ℝ :=
  ∑ m ∈ cells U V, mass U V m * distant a H m

theorem near_card (s : Finset ℕ) (H p : ℕ) :
    (s.filter (near H p)).card ≤ 2*H+1 := by
  have h : s.filter (near H p) ⊆ Icc (p-H) (p+H) := by
    intro q hq
    obtain ⟨ha,hb⟩ := (mem_filter.mp hq).2
    exact mem_Icc.mpr ⟨by omega,hb⟩
  refine (card_le_card h).trans ?_
  rw [Nat.card_Icc]
  omega

theorem band_abs (a : ℕ → ℝ) (H m : ℕ) :
    |(score a m)^2 - distant a H m| ≤ (2*(H:ℝ)+1)*diagonal a m := by
  let S := shell m
  let A (p q : ℕ) := if near H p q then (a p)^2 else 0
  have hrow (p : ℕ) : ∑ q ∈ S, A p q ≤ (2*(H:ℝ)+1)*(a p)^2 := by
    dsimp only [A]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast near_card S H p
  have hboth : ∑ p ∈ S, ∑ q ∈ S, A p q ≤ (2*(H:ℝ)+1)*diagonal a m := by
    rw [diagonal, mul_sum]
    exact sum_le_sum (fun p _ => hrow p)
  have eq : (score a m)^2 - distant a H m =
      ∑ p ∈ S, ∑ q ∈ S, if near H p q then a p*a q else 0 := by
    unfold score distant
    rw [sq, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    by_cases h : near H p q <;> simp [h]
  rw [eq]
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, (A p q + A q p)/2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
      have symm : near H q p ↔ near H p q := and_comm
      dsimp only [A]
      simp only [symm]
      by_cases h : near H p q
      · simp only [ite_eq_left h]
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a p + a q)],
          by nlinarith [sq_nonneg (a p - a q)]⟩
      · simp [h]
    _ = ∑ p ∈ S, ∑ q ∈ S, A p q := by
      simp only [← sum_div, sum_add_distrib]
      have he := sum_comm (s := S) (t := S) (f := A)
      linarith only [he]
    _ ≤ _ := hboth

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

theorem band_window (H : ℕ) {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V) :
    |(∑ m ∈ cells U V, mass U V m * (score (weight K L) m)^2) -
      farIntegral (weight K L) H U V| ≤
        (2*(H:ℝ)+1) * (degreeSum K L * V)^2 * (V-U) := by
  unfold farIntegral
  rw [← sum_sub_distrib, ← total_width hu hv, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  have hw := (clip_bounds hu hm).2.2.2
  have he : 0 ≤ mass U V m := sub_nonneg.mpr (Real.exp_le_exp.mpr
    (neg_le_neg (sub_nonneg.mp hw)))
  have hd : 0 ≤ diagonal (weight K L) m := sum_nonneg fun p _ => sq_nonneg _
  have hh : 0 ≤ 2*(H:ℝ)+1 := by positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg he]
  refine (mul_le_mul_of_nonneg_left (band_abs (weight K L) H m) he).trans ?_
  rw [mul_left_comm, mul_assoc (2*(H:ℝ)+1)]
  apply mul_le_mul_of_nonneg_left _ hh
  refine (mul_le_mul_of_nonneg_right (mass_le U V m) hd).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (diagonal_bound K L hu hm) hw

theorem far_area (H : ℕ) {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V) :
    positiveAreaCellSum (score (weight K L)) (1/2) U V ≤
      (1/2 + (2*(H:ℝ)+1)*(degreeSum K L * V)^2)*(V-U) +
        farIntegral (weight K L) H U V := by
  have h := (le_abs_self _).trans (band_window K L H hu hv)
  have ha : positiveAreaCellSum (score (weight K L)) (1/2) U V ≤
      (V-U)/2 + ∑ m ∈ cells U V, mass U V m * (score (weight K L) m)^2 := by
    rw [← total_width hu hv, sum_div, ← sum_add_distrib]
    exact sum_le_sum fun m hm => cell_young (sub_nonneg.mp (clip_bounds hu hm).2.2.2) _
  linarith

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.near_card
#print axioms FieldTarget.PrimePairs.band_abs
#print axioms FieldTarget.PrimePairs.band_window
#print axioms FieldTarget.PrimePairs.far_area
