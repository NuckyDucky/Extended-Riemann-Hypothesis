import ResiduePrimeBound
import AbelianResidues
import CellResidual

namespace FieldTarget.PrimePairs.AbelianCenter

open DyadicPrimeWindow CellResidual
open scoped Classical
open private completelySplitPrimesInCell from DedekindRelativeNonsplitArea

noncomputable section

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [IsAbelianGalois ℚ K]

/-- Beyond the exceptional primes, the abelian center is controlled by its unit classes. -/
theorem centered_bound (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1/2) :
    ∃ C ≥ 0, ∃ M : ℕ, ∀ m ≥ M,
      |centeredSplitPrimeCellScore K m| ≤ C * (m:ℝ)^(1/2+ε) := by
  obtain ⟨n,hn,S,hd,B,hB⟩ := abelian_splitting_residues K
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C,hC,M,hM⟩ := CylinderBand.ResiduePrime.shell_bound S _ hd ε hε hε'
  refine ⟨C,hC,max M (2*B), fun m hm => ?_⟩
  have he :
      (∑ p ∈ (shell m).filter (rationalPrimeSplitsCompletely K), Real.log p) =
      ∑ p ∈ shell m, if ∃ u ∈ S, (u : ZMod n) = (p : ZMod n) then Real.log p else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hcp,hp'⟩ := Finset.mem_filter.mp hp
    have hlow : m < 2 * p := (Finset.mem_filter.mp hcp).2
    exact if_congr (hB p (by omega) hp') rfl rfl
  unfold centeredSplitPrimeCellScore
  unfold shell at he
  rw [he, abs_sub_comm]
  exact hM m (by omega)

/-- An abelian lower field contributes only a residual to the signed score. -/
theorem cofinal_iff_centered :
    CofinalPositiveCellArea (score (weight K L)) ↔
      CofinalPositiveCellArea (centeredSplitPrimeCellScore L) := by
  apply cofinal_iff_of_residual _ _ (show (0 : ℝ) < 1 by norm_num)
  intro ε hε hε'
  obtain ⟨C,hC,M,hM⟩ := centered_bound K ε hε hε'
  refine ⟨C,hC,M, fun m hm => ?_⟩
  rw [degree_score, one_mul, sub_right_comm, sub_self, zero_sub, abs_neg]
  exact hM m hm

/-- For a Galois tower the deterministic width can replace the actual lower split mass. -/
theorem cofinal_iff_relative [Algebra K L] [IsGalois ℚ L] :
    CofinalPositiveCellArea (score (weight K L)) ↔
      CofinalPositiveCellArea (fun m =>
        (Module.finrank ℚ L : ℝ) * relativeNonsplitPrimeCellMass K L m -
        ((Module.finrank ℚ L : ℝ) / (Module.finrank ℚ K : ℝ) - 1) * ((m-m/2:ℕ):ℝ)) := by
  have hscore : score (weight K L) =
      fun m => centeredSplitPrimeCellScore L m - centeredSplitPrimeCellScore K m :=
    funext (degree_score K L)
  rw [hscore, ← cofinalRelativeNonsplitArea_iff_splitDifference K L]
  apply cofinal_iff_of_residual _ _ (show (0 : ℝ) < 1 by norm_num)
  intro ε hε hε'
  obtain ⟨C,hC,M,hM⟩ := centered_bound K ε hε hε'
  let r := (Module.finrank ℚ L : ℝ) / (Module.finrank ℚ K : ℝ) - 1
  refine ⟨|r| * C, mul_nonneg (abs_nonneg _) hC, M, fun m hm => ?_⟩
  have hk : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hr : r * (Module.finrank ℚ K : ℝ) =
      (Module.finrank ℚ L : ℝ) - (Module.finrank ℚ K : ℝ) := by
    unfold r
    rw [sub_mul, div_mul_cancel₀ _ hk, one_mul]
  have he : relativeNonsplitPrimeCellScore K L m -
      ((Module.finrank ℚ L : ℝ) * relativeNonsplitPrimeCellMass K L m -
        r * ((m-m/2:ℕ):ℝ)) = r * centeredSplitPrimeCellScore K m := by
    unfold relativeNonsplitPrimeCellScore completelySplitPrimesInCell centeredSplitPrimeCellScore
    rw [← hr]
    ring
  rw [one_mul, he, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM m hm) (abs_nonneg _)

end
end FieldTarget.PrimePairs.AbelianCenter

#print axioms FieldTarget.PrimePairs.AbelianCenter.centered_bound
#print axioms FieldTarget.PrimePairs.AbelianCenter.cofinal_iff_centered
#print axioms FieldTarget.PrimePairs.AbelianCenter.cofinal_iff_relative

