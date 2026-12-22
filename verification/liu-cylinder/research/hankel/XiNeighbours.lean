import XiSlope
noncomputable section
namespace XiTent
open XiTail Real Finset
variable (K : Type) [Field K] [NumberField K]

theorem neighbours : ∃ C : ℝ, 0 < C ∧ ∀ (n k j : ℕ), 2 ≤ n → k ∈ Finset.Ico n (n^2) →
    j ∈ Finset.Ico n (n^2) → ∀ t : ℝ, 0 < t → t ≤ normDef (deficit K 0) n k →
    |(j:ℝ) - k| ≤ t * Real.sqrt ((n:ℝ)*k) / (C*n) → t/2 ≤ normDef (deficit K 0) n j := by
  obtain ⟨s,hs,hl⟩ := slope K
  have hc : 0 < c := div_pos (log_pos (by norm_num)) (by norm_num)
  refine ⟨4*(s+c),by positivity,?_⟩
  intro n k j hn hk hj t ht hm hr
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk' : (0:ℝ) < k := hn'.trans_le (by exact_mod_cast (mem_Ico.mp hk).1)
  have hj' : (0:ℝ) < j := hn'.trans_le (by exact_mod_cast (mem_Ico.mp hj).1)
  let x : ℝ := (n:ℝ)*k
  let y : ℝ := (n:ℝ)*j
  have hx : 0 < x := mul_pos hn' hk'
  have hy : 0 < y := mul_pos hn' hj'
  have hm' : t*√x ≤ deficit K 0 x := by
    have h : t*√x ≤ max (deficit K 0 x) 0 := (le_div_iff₀ (sqrt_pos.mpr hx)).mp hm
    exact (le_max_iff.mp h).resolve_right (not_le.mpr (by positivity))
  have hu : t*√x ≤ c*x := by
    apply hm'.trans
    unfold deficit XiVariation.P c
    exact sub_le_self _ (sum_nonneg fun i _ => mul_nonneg (XiReduced.a_nonneg K 0 i)
      (le_max_left _ _))
  have hd : 4*(s+c)*|y-x| ≤ t*√x := by
    rw [show y-x = (n:ℝ)*(j-k:ℝ) by unfold x y; ring, abs_mul, abs_of_pos hn', ← mul_assoc, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hr
  have hdx : 4*|y-x| ≤ x := by
    apply le_of_mul_le_mul_left _ hc
    nlinarith only [hd,hu,mul_nonneg hs.le (abs_nonneg (y-x))]
  have hds : 4*s*|y-x| ≤ t*√x := by
    nlinarith only [hd,mul_nonneg hc.le (abs_nonneg (y-x))]
  have h1 : y ≤ 2*x := by linarith [le_abs_self (y-x)]
  have h2 : x ≤ 2*y := by linarith [neg_le_abs (y-x)]
  have hdiff : deficit K 0 x - deficit K 0 y ≤ s*|y-x| := by
    rcases le_total x y with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (neg_le_abs (deficit K 0 y - deficit K 0 x) |>.trans (hl x y hx h h1)) |>.trans'
        (by linarith)
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact (le_abs_self _).trans (hl y x hy h h2)
  have hroot : √y ≤ 3/2*√x := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [sq_sqrt hx.le]⟩
  refine (le_div_iff₀ (sqrt_pos.mpr hy)).mpr (le_trans ?_ (le_max_left _ _))
  linarith only [hm',hds,hdiff,mul_le_mul_of_nonneg_left hroot ht.le]
#print axioms neighbours
end XiTent
