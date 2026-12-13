import SignedPrimePairFixedWindow

/-! Ratio tests do not need a decreasing sequence of finite maxima.
A strip failure forces many very large ratios on every late window. -/
namespace FieldTarget.PrimePairs
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset
open scoped Classical
open private clippedLogEndpoint from DyadicCellArea
noncomputable section

def bigRatio (a : ℕ → ℝ) (κ U V : ℝ) :=
  (cells U V).filter fun m =>
    Real.exp (κ*U) * diagonal a m < (max (score a m) 0)^2

theorem positive_diagonal_of_score (a : ℕ → ℝ) {m : ℕ} (h : 0 < score a m) :
    0 < diagonal a m := by
  by_contra! hd
  have he : diagonal a m = 0 :=
    le_antisymm hd (sum_nonneg fun _ _ => sq_nonneg _)
  have hz := (sum_eq_zero_iff_of_nonneg (s := shell m) (f := fun p => (a p)^2)
    (fun _ _ => sq_nonneg _)).mp he
  have hs : score a m = 0 := sum_eq_zero fun p hp => by simpa using hz p hp
  exact h.ne' hs

theorem peak_is_big (a : ℕ → ℝ) (κ U V : ℝ) :
    peakCells a ⌊Real.exp (κ*U)⌋₊ U V ⊆ bigRatio a κ U V := by
  intro m hm
  obtain ⟨hc,hp⟩ := mem_filter.mp hm
  obtain ⟨hs,_,hb⟩ := peak_witness _ _ _ hp
  refine mem_filter.mpr ⟨hc,?_⟩
  rw [max_eq_left hs.le]
  have ht := Nat.lt_floor_add_one (Real.exp (κ*U))
  exact lt_trans (mul_lt_mul_of_pos_right
    (show Real.exp (κ*U) < 2*(⌊Real.exp (κ*U)⌋₊:ℝ)+1 by
      linarith [Nat.cast_nonneg (α := ℝ) ⌊Real.exp (κ*U)⌋₊])
    (positive_diagonal_of_score _ hs)) hb

theorem failing_field_ratios (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : ¬ DedekindZetaRH L) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t,
      Real.exp ((1/2+κ/2)*U) <
        ((bigRatio (weight (base L) L) κ U ((1+δ)*U)).card:ℝ) := by
  obtain ⟨κ,hk,hh,late⟩ := bad_field_many_peaks L h
  refine ⟨κ,hk,hh,fun δ hd => ?_⟩
  obtain ⟨t,ht⟩ := late δ hd
  exact ⟨t,fun U hu => lt_of_lt_of_le (ht U hu)
    (Nat.cast_le.mpr (card_le_card (peak_is_big _ _ _ _)))⟩

theorem field_of_eventual_ratio (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (C : ℝ) (M : ℕ)
    (h : ∀ m ≥ M, (max (score (weight (base L) L) m) 0)^2 ≤
      C * diagonal (weight (base L) L) m) : DedekindZetaRH L := by
  by_contra hn
  obtain ⟨κ,hk,_,late⟩ := failing_field_ratios L hn
  obtain ⟨t,ht⟩ := late 1 (by norm_num)
  let U : ℝ := max t (max (M:ℝ) (C/κ))
  have hu : t ≤ U := le_max_left _ _
  have hm : (M:ℝ) ≤ U := le_trans (le_max_left _ _) (le_max_right _ _)
  have hκ : C/κ ≤ U := le_trans (le_max_right _ _) (le_max_right _ _)
  have hc : C ≤ Real.exp (κ*U) := by
    linarith [(div_le_iff₀ hk).mp hκ,Real.add_one_le_exp (κ*U)]
  obtain ⟨m,hmem⟩ := card_pos.mp (show 0 < (bigRatio (weight (base L) L) κ U ((1+1)*U)).card from
    Nat.cast_pos (α := ℝ) |>.mp ((Real.exp_pos _).trans (ht U hu)))
  obtain ⟨hcell,hbad⟩ := mem_filter.mp hmem
  have hM : M ≤ m := le_trans (Nat.le_floor (by linarith [Real.add_one_le_exp U] : (M:ℝ) ≤ Real.exp U))
    (mem_Ico.mp hcell).1
  exact hbad.not_ge ((h m hM).trans (mul_le_mul_of_nonneg_right hc
    (sum_nonneg fun _ _ => sq_nonneg _)))

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

theorem ratio_area {C U V : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ U) (hv : U ≤ V)
    (h : ∀ m ∈ cells U V, (max (score (weight K L) m) 0)^2 ≤ C*diagonal (weight K L) m) :
    positiveAreaCellSum (score (weight K L)) (1/2) U V ≤
      Real.sqrt C * (degreeSum K L * V) * (V-U) := by
  rw [← total_width hu hv,mul_sum]
  refine sum_le_sum fun m hm => ?_
  let l := clippedLogEndpoint U V m
  let r := clippedLogEndpoint U V (m+1)
  let s := max (score (weight K L) m) 0
  have hw := (clip_bounds hu hm).2.2.2
  have hs : 0 ≤ s := le_max_right _ _
  have he : s * Real.exp (-l/2) ≤ Real.sqrt C * (degreeSum K L * V) := by
    have hv' := hu.trans hv
    refine le_of_sq_le_sq ?_ (by unfold degreeSum; positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hc, sq (Real.exp _),← Real.exp_add,
      show -l/2+-l/2 = -l by ring,mul_comm (s^2)]
    refine (mul_le_mul_of_nonneg_left (h m hm) (Real.exp_pos (-l)).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (diagonal_bound K L hu hm) hc
  have hk := cell_kernel_width (l := l) (r := r) (U := l) le_rfl (sub_nonneg.mp hw)
  calc
    _ = s * ((Real.exp (-(1/2:ℝ)*l) - Real.exp (-(1/2:ℝ)*r)) / (1/2:ℝ)) := by
      dsimp only [s,l,r]
      ring
    _ ≤ s * (Real.exp (-l/2) * (r-l)) := mul_le_mul_of_nonneg_left hk hs
    _ = s * Real.exp (-l/2) * width U V m := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right he hw

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.positive_diagonal_of_score
#print axioms FieldTarget.PrimePairs.peak_is_big
#print axioms FieldTarget.PrimePairs.failing_field_ratios
#print axioms FieldTarget.PrimePairs.field_of_eventual_ratio
#print axioms FieldTarget.PrimePairs.ratio_area
