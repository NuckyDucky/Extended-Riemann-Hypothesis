import SignedPrimePairArea
import LiuTauCetiCeiling
import GaussianRelativeCutoffCells

/-! Two exact readings of the same relative score. The Riesz input below
is explicitly prime-only. It is not the full ideal von Mangoldt sequence. -/
namespace FieldTarget.PrimePairs

open DyadicPrimeWindow Finset RampPrimeWindow LiuStepFive LiuTauCetiCeiling
open scoped Classical ArithmeticFunction.vonMangoldt

noncomputable section

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

def primeMarks (p : ℕ) : ℝ := if p.Prime then degreeMark K p - degreeMark L p else 0

def tauPrefix (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * ((n+1:ℕ):ℝ)) *
    (tauReading f ((n+1:ℕ):ℝ) / ((n+1:ℕ):ℝ) - tauReading f n / n)

theorem tauPrefix_eq (f : ℕ → ℝ) (n : ℕ) :
    tauPrefix f n = ∑ j ∈ range (n+1), Λ j * f j := by
  rw [tauPrefix, tauReading_eq_ramp, tauReading_eq_ramp, ← historicalCutoffPrefix_eq f 0]
  rfl

theorem prefix_eq (n : ℕ) :
    tauPrefix (primeMarks K L) n =
      ∑ p ∈ (range (n+1)).filter Nat.Prime, weight K L p := by
  rw [tauPrefix_eq, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [primeMarks, ite_eq_left hp, ite_eq_left hp, ArithmeticFunction.vonMangoldt_apply_prime hp, weight, mul_comm]
  · simp [hp, primeMarks]

def tauCell (f : ℕ → ℝ) (m : ℕ) := tauPrefix f m - tauPrefix f (m/2)

theorem tauCell_eq (m : ℕ) : tauCell (primeMarks K L) m = score (weight K L) m := by
  rw [tauCell, prefix_eq, prefix_eq]
  let A := (range (m+1)).filter Nat.Prime
  let B := (range (m/2+1)).filter Nat.Prime
  have hs : B ⊆ A := by
    intro p hp
    simp only [A,B,mem_filter,mem_range] at hp ⊢
    exact ⟨by omega,hp.2⟩
  have hdiff : A \ B = shell m := by
    ext p
    simp only [A,B,shell,cellIndices,mem_sdiff,mem_filter,mem_range]
    constructor
    · rintro ⟨⟨h,hp⟩,hb⟩
      exact ⟨⟨h,by have : ¬p < m/2+1 := fun h => hb ⟨h,hp⟩; omega⟩,hp⟩
    · rintro ⟨⟨h,hg⟩,hp⟩
      exact ⟨⟨h,hp⟩,fun hn => by omega⟩
  rw [← sum_sdiff_eq_sub hs, hdiff]
  rfl

theorem tauCell_eq_liu (m : ℕ) :
    tauCell (primeMarks K L) m =
      ∑ k ∈ range m, (Real.log ((k+1:ℕ):ℝ) - Real.log k) *
        ((Module.finrank ℚ K : ℝ)*splitCellSuffixCount K m k -
          (Module.finrank ℚ L : ℝ)*splitCellSuffixCount L m k) := by
  rw [tauCell_eq, degree_score, relative_cell_eq_suffix_counts]

theorem tauCell_high_suffix (m : ℕ) (E : ℝ)
    (h : E * Real.log m < tauCell (primeMarks K L) m) :
    ∃ k < m, E < (Module.finrank ℚ K : ℝ)*splitCellSuffixCount K m k -
      (Module.finrank ℚ L : ℝ)*splitCellSuffixCount L m k := by
  rw [tauCell_eq, degree_score] at h
  exact crossing_forces_suffix_deficit K L m E h

theorem tauCell_pairs (m : ℕ) :
    (tauCell (primeMarks K L) m)^2 - diagonal (weight K L) m =
      distinct (weight K L) m := by
  rw [tauCell_eq, split_square, add_sub_cancel_left]

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.tauPrefix_eq
#print axioms FieldTarget.PrimePairs.prefix_eq
#print axioms FieldTarget.PrimePairs.tauCell_eq
#print axioms FieldTarget.PrimePairs.tauCell_eq_liu
#print axioms FieldTarget.PrimePairs.tauCell_high_suffix
#print axioms FieldTarget.PrimePairs.tauCell_pairs
