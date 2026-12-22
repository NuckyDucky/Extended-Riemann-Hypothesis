import GreenGridPrice

/-! The contribution through the square is paid by the baseline alone. -/
noncomputable section
namespace GreenGrid
open Real Finset FieldTarget GreenWordWeight GreenFixedMotion
open scoped Classical
variable (L : Type) [Field L] [NumberField L]

theorem block {i n : ℕ} (hn : 0 < n) (hi : n ≤ i) :
    (n:ℝ) * (width i * max (centeredSplitPrimeCellScore L i) 0) ≤
      root i - root (i-n) := by
  have hip := hn.trans_le hi
  have hp := root_pos hip
  have hq := root_pos (Nat.succ_pos i)
  have hr : 0 ≤ root (i-n) := Real.sqrt_nonneg _
  have e1 : root i ^ 2 = i := Real.sq_sqrt (Nat.cast_nonneg _)
  have e2 : root (i+1) ^ 2 = (i:ℝ)+1 := by
    rw [root,Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_succ]
  have e3 : root (i-n) ^ 2 = (i:ℝ)-n := by
    rw [root,Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_sub hi]
  have hm : root (i+1) * root (i-n) ≤ root i ^ 2 := by
    rw [e1]
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [sq_nonneg (root (i+1) - root (i-n)),e2,e3,h]
  have hs : 2 * max (centeredSplitPrimeCellScore L i) 0 ≤ (i:ℝ)+1 := by
    have hc : centeredSplitPrimeCellScore L i ≤ ((i-i/2:ℕ):ℝ) :=
      sub_le_self _ (mul_nonneg (Nat.cast_nonneg _)
        (sum_nonneg (fun p _ => Real.log_natCast_nonneg p)))
    have h' : 2 * ((i-i/2:ℕ):ℝ) ≤ (i:ℝ)+1 := by
      exact_mod_cast (show 2 * (i-i/2) ≤ i+1 by omega)
    exact (mul_le_mul_of_nonneg_left (max_le hc (Nat.cast_nonneg _))
      (by norm_num : (0:ℝ) ≤ 2)).trans h'
  have hcost : width i * max (centeredSplitPrimeCellScore L i) 0 ≤
      1 / (root i + root (i-n)) := by
    rw [width_eq hip,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    rw [← e2] at hs
    exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ root i + root (i-n))).trans
      (by linarith only [mul_le_mul_of_nonneg_left hm hq.le])
  refine (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg n)).trans_eq ?_
  rw [← mul_div_assoc,mul_one,div_eq_iff (by positivity : root i + root (i-n) ≠ 0)]
  linarith only [e1,e3]

theorem first_blocks {n q : ℕ} (hn : 0 < n) :
    (n:ℝ)*price L n (n*q+1) ≤ root (n*q) := by
  let w (i : ℕ) := width i * max (centeredSplitPrimeCellScore L i) 0
  let A := (Ico n (n*q+1)).filter fun i => i%n = 0
  have he : A = (range q).image (fun k => n*(k+1)) := by
    ext i
    simp only [A,mem_filter,mem_Ico,mem_image,mem_range]
    constructor
    · rintro ⟨⟨hl,hg⟩,hr⟩
      obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hr
      subst i
      have hh : k ≤ q := le_of_mul_le_mul_left (Nat.le_of_lt_succ hg) hn
      cases k with
      | zero => simp at hl; omega
      | succ k => exact ⟨k,by omega,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨⟨by rw [Nat.mul_succ];omega,Nat.lt_succ_of_le
        (Nat.mul_le_mul_left n hk)⟩,Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)⟩
  have hj : Set.InjOn (fun k => n*(k+1)) ↑(range q) := by
    intro a _ b _ hab
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hn hab)
  change (n:ℝ)*(∑ i ∈ A, w i) ≤ _
  rw [he,sum_image hj,mul_sum]
  refine le_trans (b := ∑ k ∈ range q, (root (n*(k+1))-root (n*k))) (sum_le_sum ?_) ?_
  · intro k _
    have h := block L hn (i := n*(k+1)) (by rw [Nat.mul_succ]; omega)
    rwa [show n*(k+1)-n = n*k by rw [Nat.mul_succ,Nat.add_sub_cancel]] at h
  · rw [sum_range_sub (fun k => root (n*k))]
    exact sub_le_self _ (Real.sqrt_nonneg _)

theorem head {n : ℕ} (hn : 0 < n) : price L n (n^2) ≤ 1 := by
  have h : price L n (n^2) ≤ price L n (n*n+1) := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact filter_subset_filter _ (Ico_subset_Ico le_rfl (by rw [sq];omega))
    · intro i hi _
      have hx := cap_nonneg hn i
      rw [cap,max_eq_right (mem_Ico.mp (mem_filter.mp hi).1).1] at hx
      exact mul_nonneg hx (le_max_right _ _)
  apply h.trans
  apply le_of_mul_le_mul_left _ (by exact Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  refine (first_blocks L hn (q := n)).trans_eq ?_
  rw [root,Nat.cast_mul,← sq,Real.sqrt_sq (Nat.cast_nonneg _),mul_one]

#print axioms block
#print axioms first_blocks
#print axioms head
end GreenGrid
