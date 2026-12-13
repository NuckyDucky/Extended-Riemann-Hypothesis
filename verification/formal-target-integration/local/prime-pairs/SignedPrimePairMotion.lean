import SignedPrimePairArea

/-! Sharp dyadic windows. A rigorous bound on motion from both ends. -/
namespace FieldTarget.PrimePairs
open DyadicPrimeWindow Finset Filter
open scoped Classical
open private clippedLogEndpoint from DyadicCellArea
noncomputable section

def maskedPrefix (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ range (n+1), if p.Prime then a p else 0

theorem score_prefix_difference (a : ℕ → ℝ) (m : ℕ) :
    score a m = maskedPrefix a m - maskedPrefix a (m/2) := by
  unfold maskedPrefix
  rw [← sum_Ico_eq_sub _ (show m/2+1 ≤ m+1 by omega), ← sum_filter]
  have h : shell m = (Ico (m/2+1) (m+1)).filter Nat.Prime := by
    ext p
    simp only [shell, cellIndices, mem_filter, mem_range, mem_Ico]
    constructor <;> rintro ⟨⟨h,g⟩,hp⟩ <;> exact ⟨⟨by omega, by omega⟩,hp⟩
  rw [score,h]

theorem masked_prefix_motion (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    {i j : ℕ} (hij : i ≤ j) (hb : ∀ p ≤ j, p.Prime → |a p| ≤ M) :
    |maskedPrefix a j - maskedPrefix a i| ≤ ((j:ℝ)-i)*M := by
  unfold maskedPrefix
  rw [← sum_Ico_eq_sub _ (Nat.succ_le_succ hij)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (∑ _p ∈ Ico (i+1) (j+1), M) = ((j:ℝ)-i)*M := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_add_right,
      Nat.cast_sub hij]
  refine le_trans ?_ he.le
  refine sum_le_sum fun p hp => ?_
  split
  next h => exact hb p (Nat.le_of_lt_succ (mem_Ico.mp hp).2) h
  next => simpa only [abs_zero] using hM

theorem score_motion (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    {n m : ℕ} (hnm : n ≤ m) (hb : ∀ p ≤ m, p.Prime → |a p| ≤ M) :
    |score a m - score a n| ≤ 2 * ((m:ℝ)-n) * M := by
  have hi := masked_prefix_motion a M hM hnm hb
  have hj := masked_prefix_motion a M hM (show n/2 ≤ m/2 by omega)
    (fun p hp => hb p (by omega))
  have hs : ((m/2:ℕ):ℝ) + n ≤ ((n/2:ℕ):ℝ) + m := by
    exact_mod_cast (show m/2+n ≤ n/2+m by omega)
  have he := mul_le_mul_of_nonneg_right
    (show ((m/2:ℕ):ℝ) - ((n/2:ℕ):ℝ) ≤ (m:ℝ) - n by linarith) hM
  rw [score_prefix_difference, score_prefix_difference]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hi).1,(abs_le.mp hj).2],
    by linarith [(abs_le.mp hi).2,(abs_le.mp hj).1]⟩

theorem field_score_motion (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V) {n m : ℕ} (hm : m ∈ cells U V) (hn : n ≤ m) :
    |score (weight K L) m - score (weight K L) n| ≤
      2 * ((m:ℝ)-n) * (degreeSum K L * V) := by
  have hd : 0 ≤ degreeSum K L := by unfold degreeSum; positivity
  refine score_motion _ _ (mul_nonneg hd (hu.trans hv)) hn fun p hp hpr => ?_
  rw [weight, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p)]
  exact mul_le_mul (mark_bound K L p)
    ((Real.log_le_log (Nat.cast_pos.mpr hpr.pos) (Nat.cast_le.mpr hp)).trans
      (clip_bounds hu hm).2.1) (Real.log_natCast_nonneg p) hd

def blockIndex (m : ℕ) : ℕ := Nat.sqrt (m/2)

theorem block_bounds {m : ℕ} (hm : 8 ≤ m) :
    2 ≤ blockIndex m ∧ (blockIndex m)^2 ≤ m ∧
    2*(blockIndex m)^2 ≤ m ∧ m ≤ 2*(blockIndex m - 1)^2 + 8*blockIndex m := by
  let k := blockIndex m
  have hl : 2 ≤ k := Nat.le_sqrt.mpr (by omega)
  have h1 : k^2 ≤ m/2 := Nat.sqrt_le' _
  have h2 : m/2 < (k+1)^2 := Nat.lt_succ_sqrt' _
  have he : (k+1)^2 = (k-1)^2 + 4*k := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    rw [hj, Nat.add_sub_cancel_left]
    ring
  change 2 ≤ k ∧ k^2 ≤ m ∧ 2*k^2 ≤ m ∧ m ≤ 2*(k-1)^2 + 8*k
  omega

/-- Both signs are controlled before discarding the negative part. -/
theorem area_motion (f g : ℕ → ℝ) (C : ℝ) {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V)
    (h : ∀ m ∈ cells U V, (f m - g m)^2 ≤ (m:ℝ)*(C*V)^2) :
    |positiveAreaCellSum f (1/2) U V - positiveAreaCellSum g (1/2) U V| ≤
      (1/2 + (C*V)^2) * (V-U) := by
  unfold positiveAreaCellSum
  rw [← sum_sub_distrib, ← total_width hu hv, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  obtain ⟨hm1,_,hl,hw⟩ := clip_bounds hu (show m ∈ cells U V from hm)
  have he := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hm1)).mp hl
  have hexp : Real.exp (-clippedLogEndpoint U V m) * m ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact he
  have hmass : 0 ≤ mass U V m := sub_nonneg.mpr
    (Real.exp_le_exp.mpr (neg_le_neg (sub_nonneg.mp hw)))
  have he' : mass U V m * (f m - g m)^2 ≤ (C*V)^2 * width U V m := by
    refine (mul_le_mul (mass_le U V m) (h m hm) (sq_nonneg _)
      (hmass.trans (mass_le U V m))).trans ?_
    calc
      _ = (Real.exp (-clippedLogEndpoint U V m) * m) * ((C*V)^2 * width U V m) := by ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) hw) hexp
  rw [← sub_mul, ← sub_div, abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by
      have hw' := sub_nonneg.mp hw
      linarith only [hw'])))]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (abs_max_sub_max_le_abs _ _ _) (by norm_num))
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (by
      have hw' := sub_nonneg.mp hw
      linarith only [hw'])))).trans ?_
  have hy := cell_young (sub_nonneg.mp hw) |f m - g m|
  rw [max_eq_left (abs_nonneg _),sq_abs] at hy
  refine hy.trans ?_
  change width U V m / 2 + mass U V m * (f m - g m)^2 ≤ _
  linarith only [he']

theorem cofinal_area_transfer (f g : ℕ → ℝ) (C : ℝ)
    (h : ∀ {U V : ℝ}, 0 ≤ U → U ≤ V → ∀ m ∈ cells U V,
      (f m - g m)^2 ≤ (m:ℝ)*(C*V)^2)
    (hg : CofinalPositiveCellArea g) : CofinalPositiveCellArea f := by
  intro κ hk hk'
  obtain ⟨δ,hd,good⟩ := hg (κ/2) (by linarith) (by linarith)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (absorb_diagonal C δ κ hd hk)
  refine ⟨δ,hd,fun t => ?_⟩
  obtain ⟨U,hU,hu,hg'⟩ := good (max t b)
  refine ⟨U,(le_max_left _ _).trans hU,hu,?_⟩
  have hv : U ≤ (1+δ)*U := by nlinarith [mul_nonneg hd.le hu]
  have he := (abs_le.mp (area_motion f g C hu hv (h hu hv))).2
  linarith only [he,hg',hb U ((le_max_right t _).trans hU)]

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.score_prefix_difference
#print axioms FieldTarget.PrimePairs.masked_prefix_motion
#print axioms FieldTarget.PrimePairs.score_motion
#print axioms FieldTarget.PrimePairs.field_score_motion
#print axioms FieldTarget.PrimePairs.block_bounds
#print axioms FieldTarget.PrimePairs.area_motion
#print axioms FieldTarget.PrimePairs.cofinal_area_transfer
