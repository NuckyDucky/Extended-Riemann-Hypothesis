import XiPersistent
import CylinderRankPrime

noncomputable section
namespace XiTent
open FieldTarget NumberField Finset DyadicPrimeWindow
open scoped Classical

theorem cell_score (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (m : ℕ) (hm : 2*(discr K).natAbs ≤ m) :
    XiDyadic.Δ (XiReduced.a K 0) m =
      centeredSplitPrimeCellScore K m - ((m%2:ℕ):ℝ)/2 := by
  have hsub : Icc 1 (m/2) ⊆ Icc 1 m := by
    intro i hi
    simp only [mem_Icc] at *
    omega
  have hcell : Icc 1 m \ Icc 1 (m/2) = cellIndices m := by
    ext i
    simp only [mem_sdiff,mem_Icc,cellIndices,mem_filter,mem_range]
    omega
  have hsum : ∑ p ∈ cellIndices m, XiReduced.a K 0 p =
      (Module.finrank ℚ K : ℝ) *
        ∑ p ∈ ((cellIndices m).filter Nat.Prime).filter
          (rationalPrimeSplitsCompletely K), Real.log p := by
    rw [sum_filter,sum_filter,mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hlarge : (discr K).natAbs < p := by
      have := (mem_filter.mp hp).2
      omega
    have hd : ¬ (p:ℤ) ∣ discr K := fun hh => by
      have hi : p ∣ (discr K).natAbs := by
        simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hh
      exact hlarge.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) hi)
    by_cases h : Nat.Prime p
    · simp only [XiReduced.a,dite_eq_left h,ite_eq_left h.pos,ite_eq_left h,
        RankPaint.old_singles K ⟨p,h⟩ hd]
      by_cases hs : rationalPrimeSplitsCompletely K p <;> simp [hs]
    · simp [XiReduced.a,h]
  have hdiv : ((m%2:ℕ):ℝ) + 2*((m/2:ℕ):ℝ) = m := by
    exact_mod_cast Nat.mod_add_div m 2
  unfold XiDyadic.Δ XiDyadic.S centeredSplitPrimeCellScore
  rw [Nat.floor_div_ofNat,Nat.floor_natCast,← sum_sdiff_eq_sub hsub,hcell,hsum,
    Nat.cast_sub (Nat.div_le_self m 2)]
  linarith

#print axioms cell_score
end XiTent
