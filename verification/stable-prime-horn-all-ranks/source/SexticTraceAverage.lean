import SexticTraceLogWindow
import Discriminant23CubicRootTrace
import DedekindRelativePrimePrefix

namespace SuperZetaResearch.LiuComparison

open Nat Finset ArtinPrimitiveRootsConjecture FieldTarget NumberField
open SuperZetaResearch.Discriminant23SplitMass
open scoped Classical

noncomputable section

private def threeCyclePrimes (M : ℕ) : Finset ℕ :=
  (primesLE M).filter (fun p => sexticPrimeCodeCount p = 0)

def threeCyclePrefix (M : ℕ) : ℝ := ∑ p ∈ threeCyclePrimes M, Real.log p

private theorem prefix_partition (M : ℕ) :
    threeCyclePrefix M = (∑ p ∈ threeCycleBand M, Real.log p) + threeCyclePrefix (M / 2) := by
  have upper : (threeCyclePrimes M).filter (fun p => M < 2*p) = threeCycleBand M := by
    ext p
    simp only [threeCyclePrimes, threeCycleBand, mem_filter]
    tauto
  have lower : (threeCyclePrimes M).filter (fun p => ¬M < 2*p) = threeCyclePrimes (M/2) := by
    ext p
    simp only [threeCyclePrimes, mem_filter, mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_,hp⟩,hc⟩,hw⟩
      exact ⟨⟨by omega,hp⟩,hc⟩
    · rintro ⟨⟨hp,hprime⟩,hc⟩
      exact ⟨⟨⟨by omega,hprime⟩,hc⟩,by omega⟩
  unfold threeCyclePrefix
  rw [← upper, ← lower, sum_filter_add_sum_filter_not]

open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

private theorem cyclePrimes_eq_nonsplit (n : ℕ) :
    threeCyclePrimes n = relativeGoodNonsplitPrimes F23 L23 n := by
  classical
  ext p
  simp only [threeCyclePrimes, mem_filter, mem_primesLE, relativeGoodNonsplitPrimes,
    relativeGoodSplitPrimes, mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨hle,hp⟩,hz⟩
    have h23 : p ≠ 23 := by
      rintro rfl
      have hpos : 0 < sexticPrimeCodeCount 23 := by
        rw [sexticPrimeCodeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
        decide +kernel
      exact hpos.ne' hz
    have h := discriminant23CubicRootCount_eq_split_indicators hp h23
    rw [← sexticPrimeCodeCount_eq_rootCount hp,hz] at h
    have hd := discriminant23_not_dvd_discr hp h23
    have hg : relativeGoodPrime F23 L23 p := ⟨hp,hd⟩
    by_cases hF : rationalPrimeSplitsCompletely F23 p <;>
      by_cases hL : rationalPrimeSplitsCompletely L23 p <;> simp_all
  · rintro ⟨⟨hle,hg,hF⟩,hL⟩
    have h23 : p≠23 := by
      rintro rfl
      apply hg.2.1
      rw [discriminant23_quadratic_discriminant]
      norm_num
    have h := discriminant23CubicRootCount_eq_split_indicators hg.1 h23
    rw [← sexticPrimeCodeCount_eq_rootCount hg.1] at h
    exact ⟨⟨hle,hg.1⟩,by simpa [hF,hL] using h⟩

private theorem cyclePrimes_eq_range (n : ℕ) :
    threeCyclePrimes n = (range (n+1)).filter (fun p => p.Prime ∧ sexticPrimeCodeCount p=0) := by
  ext p
  simp only [threeCyclePrimes, mem_filter, mem_primesLE, mem_range, Nat.lt_succ_iff]
  tauto

#print axioms prefix_partition
#print axioms cyclePrimes_eq_nonsplit

end
end SuperZetaResearch.LiuComparison
