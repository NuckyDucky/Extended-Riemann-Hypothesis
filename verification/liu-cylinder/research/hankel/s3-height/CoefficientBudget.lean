import ContractionExtension

/-! The tail of a geometric Hankel kernel, including the explicit
coefficient budget for the first 66 moments. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Extension

open Finset

local notation "r₀" => (1/10 : ℝ)

def beyond (m k : ℕ) := if m ≤ k then r₀ ^ k else 0

theorem row_tail (m i N : ℕ) :
    (∑ j ∈ range N, beyond m (i+j)) ≤ (10/9 : ℝ)*r₀^(max m i) := by
  have h : (∑ j ∈ range N, beyond m (i+j)) +
      (10/9 : ℝ)*r₀^(max m (i+N)) = (10/9 : ℝ)*r₀^(max m i) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have hstep : beyond m (i+N) + (10/9 : ℝ)*r₀^(max m (i+N.succ)) =
          (10/9 : ℝ)*r₀^(max m (i+N)) := by
        unfold beyond
        by_cases ha : m ≤ i+N
        · rw [ite_eq_left ha, max_eq_right ha, max_eq_right (by omega : m ≤ i + N.succ),
            Nat.add_succ, pow_succ]
          ring
        · rw [ite_eq_right ha, max_eq_left (by omega : i+N.succ ≤ m),
            max_eq_left (by omega : i+N ≤ m), zero_add]
      rw [add_assoc,hstep,ih]
  exact (le_add_of_nonneg_right (by positivity)).trans h.le

theorem row_sum (m N : ℕ) :
    (∑ i ∈ range N, r₀^(max m i)) ≤ ((m:ℝ)+10/9)*r₀^m := by
  have he : ∀ i : ℕ, r₀^(max m i) = (if i < m then r₀^m else 0) + beyond m i := by
    intro i
    unfold beyond
    rcases lt_or_ge i m with h|h
    · rw [max_eq_left h.le,ite_eq_left h,ite_eq_right h.not_ge,add_zero]
    · rw [max_eq_right h,ite_eq_right h.not_gt,ite_eq_left h,zero_add]
  simp_rw [he]
  rw [sum_add_distrib, add_mul]
  apply add_le_add
  · rw [← sum_filter]
    have hs : (range N).filter (· < m) ⊆ range m := by
      intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    have := sum_le_sum_of_subset_of_nonneg hs (f := fun _ => r₀^m) (by intros; positivity)
    simpa using this
  · simpa using row_tail m 0 N

def allowance (m : ℕ) : ℝ := 10/9 * (((m:ℝ)+10/9)*r₀^m)

theorem both_tails (m N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, beyond m (i+j)) ≤ allowance m := by
  apply (sum_le_sum (s := range N) (fun i _ => row_tail m i N)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (row_sum m N) (by norm_num)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem model_error (S : Shift V) {a : ℕ → ℝ} {d : ℕ} (h : S.Block a d)
    {U : ℝ} (ha : ∀ k, |a k| ≤ U*r₀^k) {C : ℝ} (hC : U + a 0 ≤ C)
    (k : ℕ) : |a k - S.moment k| ≤ C*beyond (2*d+2) k := by
  by_cases hk : k < 2*d+2
  · rw [S.matches_block h k hk, sub_self, abs_zero, beyond, ite_eq_right hk.not_ge, mul_zero]
  · have h0 := S.matches_block h 0 (by omega)
    rw [beyond, ite_eq_left (le_of_not_gt hk)]
    calc
      _ ≤ |a k| + |S.moment k| := abs_sub _ _
      _ ≤ U*r₀^k + S.moment 0*r₀^k := add_le_add (ha k) (S.decay k)
      _ ≤ _ := by
        rw [h0, ← add_mul]
        exact mul_le_mul_of_nonneg_right hC (by positivity)

theorem budget (S : Shift V) {a : ℕ → ℝ} {d : ℕ} (h : S.Block a d)
    {U : ℝ} (ha : ∀ k, |a k| ≤ U*r₀^k) {C : ℝ} (hC : U + a 0 ≤ C) (hc : 0 ≤ C)
    (N : ℕ) (p : ℕ → ℝ) {H : ℝ} (hp : ∀ i < N, |p i| ≤ H) :
    -(H^2*C*allowance (2*d+2)) ≤ hankel a N p := by
  have hdiff : hankel S.moment N p - hankel a N p ≤ H^2*C*allowance (2*d+2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (both_tails (2*d+2) N)
      (by positivity : 0 ≤ H^2*C))
    unfold hankel
    rw [← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_sub_comm, mul_assoc (H^2)]
    have h1 : |p i| * |p j| ≤ H^2 := by
      rw [sq]
      exact mul_le_mul (hp i (mem_range.mp hi)) (hp j (mem_range.mp hj)) (abs_nonneg _)
        ((abs_nonneg _).trans (hp i (mem_range.mp hi)))
    exact mul_le_mul h1 (model_error S h ha hC _) (abs_nonneg _) (sq_nonneg H)
  linarith only [hdiff, S.positive N p]

set_option maxRecDepth 4096 in
theorem constant_budget : ((10:ℝ)^31)^2 * (26/5) * allowance (2*32+2) + 65/72 < 1 := by
  norm_num [allowance]

set_option maxRecDepth 4096 in
/-- The scalar calculation for the S₃ certificate. H, U and the
matrix and tail bounds are explicit hypotheses. -/
theorem bounded_height (S : Shift V) {a : ℕ → ℝ} (h : S.Block a 32)
    {U : ℝ} (ha : ∀ k, |a k| ≤ U*r₀^k) (hC : U + a 0 ≤ 26/5)
    (N : ℕ) (p : ℕ → ℝ) (hp : ∀ i < N, |p i| ≤ 10^31)
    {gap : ℝ} (ht : hankel a N p - gap ≤ 65/72) : -1 < gap := by
  have hb := budget S h ha hC (by norm_num) N p hp
  have hs : -(1:ℝ) < -(((10:ℝ)^31)^2 * (26/5) * allowance (2*32+2) + 65/72) := by
    exact neg_lt_neg_iff.mpr constant_budget
  rw [neg_add, ← sub_eq_add_neg] at hs
  exact hs.trans_le ((sub_le_sub hb le_rfl).trans (sub_le_comm.mp ht))

end FieldTarget.CylinderThesis.Extension
end

#print axioms FieldTarget.CylinderThesis.Extension.budget
#print axioms FieldTarget.CylinderThesis.Extension.bounded_height
