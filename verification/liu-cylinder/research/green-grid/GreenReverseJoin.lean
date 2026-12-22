import GreenBalanceTransfer

/-! A large join localizes cancellation to two actual adjacent windows.
A finite sequence of cuts is joined from left to right. -/
namespace GreenReverseJoin
open PrimeHorn PrimeHorn.AllRanks GreenWindowTensor GreenInkTensor GreenJoin Finset

theorem large_fee {x y F : ℝ} (hf : 0 ≤ F) (h : F < fee x y) :
    x*y < 0 ∧ F < |x| ∧ F < |y| ∧ x*y < -(F^2) := by
  have hx : |x| ≤ |x+y| + |y| := by
    simpa using abs_sub (x+y) y
  have hy : |y| ≤ |x+y| + |x| := by
    simpa using abs_sub (x+y) x
  have hp : F^2 < max (-(x*y)) 0 := by
    rw [← GreenTensorFee.fee_product, sq]
    exact (mul_le_mul_of_nonneg_right h.le hf).trans_lt
      (mul_lt_mul_of_pos_left (h.trans_le (le_add_of_nonneg_right (abs_nonneg _))) (hf.trans_lt h))
  have hs := (lt_max_iff.mp hp).resolve_right (not_lt.mpr (sq_nonneg F))
  unfold fee at h
  exact ⟨by linarith only [hs, sq_nonneg F], by linarith only [h,hy],
    by linarith only [h,hx], by linarith only [hs]⟩

theorem localize (P : PlaceChoices) {a b c L R F : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hl : area P a b ≤ L) (hr : area P b c ≤ R)
    (hf : 0 ≤ F) (big : L+R+F < area P a c) :
    net a b * net b c < 0 ∧ F < |net a b| ∧ F < |net b c| ∧
    kk (outer (q a b) (q b c)) < -3*F^2 := by
  rw [GreenBalanceTransfer.area_join P ha hab hbc] at big
  obtain ⟨h,x,y,z⟩ := large_fee (x := net a b) (y := net b c) hf (by linarith)
  refine ⟨h,x,y,?_⟩
  rw [q,q,kk_ink]
  linarith only [z]

theorem saved_localize {I : Type} [Fintype I] [DecidableEq I]
    (P : PlaceChoices) (r : Plan I) (i j : I) (hi : i ∈ r.tags) (hj : j ∈ r.tags)
    (ei : r.exponent i = 1) (ej : r.exponent j = 1)
    {a b c L R F : ℝ} (si : r.source i = (a,b)) (sj : r.source j = (b,c))
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hl : area P a b ≤ L) (hr : area P b c ≤ R)
    (hf : 0 ≤ F) (big : L+R+F < area P a c) :
    net a b * net b c < 0 ∧ F < |net a b| ∧ F < |net b c| ∧
    kk (outer (saved r i) (saved r j)) < -3*F^2 := by
  rw [GreenWindowTensor.pair r i j hi hj ei ej,si,sj]
  exact localize P ha hab hbc hl hr hf big

theorem chain (P : PlaceChoices) (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0)
    (n : ℕ) :
    area P (t 0) (t (n+1)) = area P (t 0) (t 1) +
      ∑ k ∈ range n, (area P (t (k+1)) (t (k+2)) +
        fee (net (t 0) (t (k+1))) (net (t (k+1)) (t (k+2)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [GreenBalanceTransfer.area_join P h0 (ht (Nat.zero_le (n+1))) (ht (Nat.le_succ _)),
      ih, sum_range_succ]
    ring

/-- If the total exceeds the sum of local areas and all allocated fees,
some prefix and its next cell have opposite nets beyond their allowance. -/
theorem chain_witness (P : PlaceChoices) (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0)
    (n : ℕ) (F : ℕ → ℝ) (hf : ∀ k < n, 0 ≤ F k)
    (big : area P (t 0) (t 1) + (∑ k ∈ range n,
      (area P (t (k+1)) (t (k+2)) + F k)) < area P (t 0) (t (n+1))) :
    ∃ k < n, net (t 0) (t (k+1)) * net (t (k+1)) (t (k+2)) < 0 ∧
      F k < |net (t 0) (t (k+1))| ∧ F k < |net (t (k+1)) (t (k+2))| ∧
      kk (outer (q (t 0) (t (k+1))) (q (t (k+1)) (t (k+2)))) < -3*(F k)^2 := by
  rw [chain P t ht h0 n] at big
  by_contra no
  apply big.not_ge
  apply add_le_add_right
  refine sum_le_sum fun k hk => ?_
  apply add_le_add_right
  by_contra! h
  have h₁ := ht (Nat.zero_le (k+1))
  have h₂ := ht (Nat.le_succ (k+1))
  have h₃ := mem_range.mp hk
  exact no ⟨k,h₃,localize P h0 h₁ h₂ le_rfl le_rfl (hf k h₃)
    (by rw [GreenBalanceTransfer.area_join P h0 h₁ h₂]; exact add_lt_add_right h _)⟩

#print axioms chain_witness
#print axioms large_fee
#print axioms localize
#print axioms saved_localize
#print axioms chain
end GreenReverseJoin
