import XiGreen
noncomputable section
namespace XiTent
open Real Finset FieldTarget
set_option maxHeartbeats 1100000

/- Adapted from green-grid/GreenWordWeight.lean, width_eq. -/
def width (i : ℕ) : ℝ := 2 / √(i:ℝ) - 2 / √((i+1:ℕ):ℝ)
lemma width_eq {i : ℕ} (hi : 0 < i) :
    width i = 2 / (√(i:ℝ) * √((i+1:ℕ):ℝ) * (√(i:ℝ) + √((i+1:ℕ):ℝ))) := by
  have e : √((i+1:ℕ):ℝ)^2 - √(i:ℝ)^2 = 1 := by
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
    push_cast
    ring
  unfold width
  field_simp
  linarith only [e]

lemma width_lower {i : ℕ} (hi : 0 < i) :
    1 / (4*(i:ℝ)*√(i:ℝ)) ≤ width i := by
  have h : √((i+1:ℕ):ℝ) ≤ 2*√(i:ℝ) := by
    rw [sqrt_le_iff]
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
    push_cast
    exact ⟨by positivity, by nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) i)]⟩
  rw [width_eq hi,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ √(i:ℝ) * (2*√(i:ℝ)) * (√(i:ℝ) + 2*√(i:ℝ)) := by gcongr
    _ = 6*(i:ℝ)*√(i:ℝ) := by
      rw [show √(i:ℝ) * (2*√(i:ℝ)) = 2*i by nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) i)]]
      ring
    _ ≤ _ := by nlinarith [show 0 ≤ (i:ℝ)*√(i:ℝ) by positivity]

variable (K : Type) [Field K] [NumberField K]

def price (n b : ℕ) : ℝ :=
  ∑ j ∈ Ico n b, width (n*j) * max (centeredSplitPrimeCellScore K (n*j)) 0

private def fee (n j : ℕ) := 8*(n:ℝ) * (width (n*j) *
  max (centeredSplitPrimeCellScore K (n*j)) 0) / j

private lemma fee_pos {n j : ℕ} (hn : 0 < n) (hj : 0 < j) : 0 ≤ fee K n j := by
  have hw := (show (0:ℝ) ≤ 1 / (4*((n*j:ℕ):ℝ)*√((n*j:ℕ):ℝ)) by positivity).trans
    (width_lower (Nat.mul_pos hn hj))
  unfold fee
  positivity

private lemma atom_bound {n k j : ℕ} (hn : 0 < n) (hk : 0 < k) (hj : j ∈ Ico k (2*k)) :
    wt k * ((n:ℝ)*k) * (greenCell K (n*j) * (1/((n:ℝ)*j) - 1/((n:ℝ)*↑(j+1:ℕ)))) /
      √((n:ℝ)*k) ≤ fee K n j := by
  have hj' := hk.trans_le (mem_Ico.mp hj).1
  have h2 : (j:ℝ) ≤ 2*k := by exact_mod_cast (mem_Ico.mp hj).2.le
  have hs : √((n:ℝ)*j) ≤ 2*√((n:ℝ)*k) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith [sq_sqrt (show (0:ℝ) ≤ n*(k:ℝ) by positivity),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)]
  have hw := width_lower (Nat.mul_pos hn hj')
  push_cast at hw
  let A := max (centeredSplitPrimeCellScore K (n*j)) 0
  have ha : 0 ≤ A := le_max_right _ _
  have hb : greenCell K (n*j) ≤ A :=
    (sub_le_self _ (by positivity)).trans (le_max_left _ _)
  unfold wt fee
  calc
    _ = greenCell K (n*j) / ((j:ℝ)*(j+1)*√((n:ℝ)*k)) := by
      push_cast
      field_simp
      ring
    _ ≤ A / ((j:ℝ)*(j+1)*√((n:ℝ)*k)) := div_le_div_of_nonneg_right hb (by positivity)
    _ ≤ 8*(n:ℝ) * (1/(4*((n:ℝ)*j)*√((n:ℝ)*j))*A) / j := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      field_simp
      rw [mul_comm (j:ℝ) (n:ℝ)]
      nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ A*(j:ℝ) by positivity),
        show 0 ≤ A*√((n:ℝ)*k) by positivity]
    _ ≤ _ := by gcongr

theorem price_bound {n : ℕ} (hn : 2 ≤ n) {b : ℕ} (hb : 2*n^2 ≤ b) :
    (∑ k ∈ Ico n (n^2), wt k * greenNorm K n k) ≤ 8 * n * price K n b := by
  have hn' : 0 < n := by omega
  let S := Ico n (n^2)
  let T := Ico n b
  calc
    _ ≤ ∑ k ∈ S, ∑ j ∈ T, if k ≤ j then fee K n j else 0 := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hkn,hkn'⟩ := mem_Ico.mp hk
      have hk' := hn'.trans_le hkn
      rw [← sum_filter]
      refine le_trans (b := ∑ j ∈ Ico k (2*k), fee K n j) ?_ ?_
      · by_cases h : 0 ≤ green K n k
        · rw [greenNorm,max_eq_left h,green,stencil,← mul_div_assoc,← mul_assoc,
            mul_sum,Finset.sum_div]
          exact sum_le_sum fun j hj => atom_bound K hn' hk' hj
        · rw [greenNorm,max_eq_right (le_of_not_ge h), zero_div,mul_zero]
          exact sum_nonneg fun j hj => fee_pos K hn' (hk'.trans_le (mem_Ico.mp hj).1)
      · refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro j hj
          obtain ⟨hl,hu⟩ := mem_Ico.mp hj
          exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hkn.trans hl,by omega⟩,hl⟩
        · intro j hj _
          exact fee_pos K hn' (hk'.trans_le (mem_filter.mp hj).2)
    _ ≤ _ := by
      rw [sum_comm,price,mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' := hn'.trans_le (mem_Ico.mp hj).1
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have hcard : (S.filter (fun k => k ≤ j)).card ≤ j := by
        have hs : S.filter (fun k => k ≤ j) ⊆ Ioc 0 j := by
          intro k hk
          obtain ⟨hk,hkj⟩ := mem_filter.mp hk
          exact mem_Ioc.mpr ⟨hn'.trans_le (mem_Ico.mp hk).1,hkj⟩
        simpa using card_le_card hs
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hcard)
        (fee_pos K hn' hj')).trans ?_
      unfold fee
      rw [mul_div_cancel₀ _ (by positivity : (j:ℝ) ≠ 0)]
#print axioms price_bound
end XiTent
