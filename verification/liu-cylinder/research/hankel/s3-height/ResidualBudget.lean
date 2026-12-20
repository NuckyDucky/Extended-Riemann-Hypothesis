import CoefficientBudget

/-! Transfer a weighted error on the moment sequence to a height bound.
The coefficient comparison and the finite-cutoff tail are explicit inputs. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Extension

open Finset

theorem count_pairs (u : ℕ → ℝ) (r : ℕ) :
    (∑ i ∈ range r, ∑ j ∈ range (r-i), u (i+j)) =
      ∑ k ∈ range r, ((k:ℝ)+1) * u k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step : ∀ i ∈ range (r+1), (∑ j ∈ range (r+1-i), u (i+j)) =
        (∑ j ∈ range (r-i), u (i+j)) + u r := by
      intro i hi
      rw [mem_range] at hi
      rw [show r+1-i = r-i+1 from by omega, sum_range_succ,
          show i+(r-i) = r from by omega]
    rw [sum_congr rfl step, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        sum_range_succ (f := fun i => ∑ j ∈ range (r-i), u (i+j)), ih,
        Nat.sub_self, sum_range_zero, add_zero, Nat.cast_add, Nat.cast_one,
        sum_range_succ]

theorem square_le_triangle (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, u (i+j)) ≤
      ∑ k ∈ range (2*N), ((k:ℝ)+1) * u k := by
  rw [← count_pairs]
  calc
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range (2*N-i), u (i+j) := by
      refine sum_le_sum fun i hi => ?_
      rw [mem_range] at hi
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => hu _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ =>
      sum_nonneg fun j _ => hu _

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A single bound for every prefix of the weighted residual controls every
length and all coefficient signs, including rows with leading zeros. -/
theorem residual_floor (S : Shift V) {a : ℕ → ℝ} {E : ℝ}
    (he : ∀ r, (∑ k ∈ range r, ((k:ℝ)+1) * |a k - S.moment k|) ≤ E)
    (N : ℕ) (p : ℕ → ℝ) {H : ℝ} (hp : ∀ i < N, |p i| ≤ H) :
    -(H^2*E) ≤ hankel a N p := by
  have htotal := (square_le_triangle (fun k => |a k - S.moment k|)
    (fun k => abs_nonneg _) N).trans (he (2*N))
  have hdiff : hankel S.moment N p - hankel a N p ≤ H^2*E := by
    apply le_trans _ (mul_le_mul_of_nonneg_left htotal (sq_nonneg H))
    unfold hankel
    rw [← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_sub_comm, sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hp i (mem_range.mp hi)) (hp j (mem_range.mp hj)) (abs_nonneg _)
        ((abs_nonneg _).trans (hp i (mem_range.mp hi)))) (abs_nonneg _)
  linarith only [hdiff, S.positive N p]

set_option maxRecDepth 4096 in
/-- The prime-power tail for stages n ≥ 11 and the arithmetic residual
certificate suffice for a uniform floor at coefficient height 10^83. -/
theorem residual_height (S : Shift V) {a : ℕ → ℝ}
    (he : ∀ r, (∑ k ∈ range r, ((k:ℝ)+1) * |a k - S.moment k|) ≤ 2/10^167)
    (N : ℕ) (p : ℕ → ℝ) (hp : ∀ i < N, |p i| ≤ 10^83)
    {gap : ℝ} (ht : hankel a N p - gap ≤ 65/108) : -1 < gap := by
  have hb := residual_floor S he N p hp
  have hs : -(1:ℝ) < -(((10:ℝ)^83)^2 * (2/10^167) + 65/108) := by norm_num
  rw [neg_add, ← sub_eq_add_neg] at hs
  exact hs.trans_le ((sub_le_sub hb le_rfl).trans (sub_le_comm.mp ht))

end FieldTarget.CylinderThesis.Extension
end

#print axioms FieldTarget.CylinderThesis.Extension.residual_floor
#print axioms FieldTarget.CylinderThesis.Extension.residual_height
