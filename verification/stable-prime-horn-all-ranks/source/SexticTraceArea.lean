import SexticExactTraceWindow
import Discriminant23ContourWindow
import Discriminant23PrimeMellin

namespace SuperZetaResearch.LiuComparison

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow FieldTarget Finset NumberField
open SuperZetaResearch.Discriminant23SplitMass
open private threeCyclePrimes cyclePrimes_eq_nonsplit from SexticTraceAverage
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace
open scoped Classical

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- Unlike the two-cutoff mass, this counts each included prime with weight log p. -/
def quadraticSplitPrefix (M : ℕ) : ℝ :=
  ∑ p ∈ relativeGoodSplitPrimes F23 L23 M, Real.log p

private theorem classWeight_prefix (M : ℕ) :
    ∑ n ∈ range (M+1), discriminant23PrimeLogWeight n =
      3 * threeCyclePrefix M - 2 * quadraticSplitPrefix M := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  have h := relativeGoodPrimePrefix_eq_nonsplit F23 L23 M
  simp only [relativeGoodPrimeScore_eq_twice_classLogWeight, ← mul_sum,
    discriminant23QuadraticSubfield_finrank, discriminant23_galois_field_finrank,
    ← cyclePrimes_eq_nonsplit] at h
  unfold threeCyclePrefix quadraticSplitPrefix
  push_cast at h
  linarith only [h]

private def splitCodes (M : ℕ) : Finset ℕ :=
  (Nat.primesLE M).filter (fun p => sexticPrimeCodeCount p = 3)

private theorem splitCodes_eq (M : ℕ) :
    splitCodes M =
      (relativeGoodSplitPrimes F23 L23 M).filter (fun p => rationalPrimeSplitsCompletely L23 p) := by
  ext p
  simp only [splitCodes, mem_filter, Nat.mem_primesLE, relativeGoodSplitPrimes,
    mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨hle,hp⟩,hcount⟩
    have h23 : p ≠ 23 := by
      rintro rfl
      have : sexticPrimeCodeCount 23 ≠ 3 := by
        rw [sexticPrimeCodeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
        decide +kernel
      exact this hcount
    have hd := discriminant23_not_dvd_discr hp h23
    have h := discriminant23CubicRootCount_eq_split_indicators hp h23
    rw [← sexticPrimeCodeCount_eq_rootCount hp, hcount] at h
    refine ⟨⟨hle, ⟨hp, hd⟩, ?_⟩, ?_⟩ <;>
      by_cases hF : rationalPrimeSplitsCompletely F23 p <;>
      by_cases hL : rationalPrimeSplitsCompletely L23 p <;> simp_all
  · rintro ⟨⟨hle,hg,hF⟩,hL⟩
    have h23 : p ≠ 23 := by
      rintro rfl
      apply hg.2.1
      rw [discriminant23_quadratic_discriminant]
      norm_num
    have h := discriminant23CubicRootCount_eq_split_indicators hg.1 h23
    rw [← sexticPrimeCodeCount_eq_rootCount hg.1] at h
    norm_num [hF,hL] at h
    exact ⟨⟨hle,hg.1⟩,by exact_mod_cast h⟩

private theorem sum_splitCodes (M : ℕ) :
    ∑ p ∈ splitCodes M, Real.log p = quadraticSplitPrefix M - threeCyclePrefix M := by
  rw [splitCodes_eq]
  have h := sum_filter_add_sum_filter_not (relativeGoodSplitPrimes F23 L23 M)
    (fun p => rationalPrimeSplitsCompletely L23 p) (fun p => Real.log p)
  unfold quadraticSplitPrefix threeCyclePrefix
  rw [cyclePrimes_eq_nonsplit, relativeGoodNonsplitPrimes]
  linarith only [h]

private theorem splitShell_log (M : ℕ) :
    Real.log (exactSplitShell M) = (quadraticSplitPrefix M - threeCyclePrefix M) -
      (quadraticSplitPrefix (M/2) - threeCyclePrefix (M/2)) := by
  have upper : (splitCodes M).filter (fun p => M<2*p) =
      (Nat.primesLE M).filter (fun p => M<2*p ∧ sexticPrimeCodeCount p=3) := by
    ext p
    simp only [splitCodes,mem_filter]
    tauto
  have lower : (splitCodes M).filter (fun p => ¬M<2*p) = splitCodes (M/2) := by
    ext p
    simp only [splitCodes,mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_,hp⟩,hc⟩,hw⟩
      exact ⟨⟨by omega,hp⟩,hc⟩
    · rintro ⟨⟨hp,hprime⟩,hc⟩
      exact ⟨⟨⟨by omega,hprime⟩,hc⟩,by omega⟩
  have h := sum_filter_add_sum_filter_not (splitCodes M) (fun p => M<2*p) (fun p => Real.log p)
  rw [upper,lower,sum_splitCodes,sum_splitCodes] at h
  rw [exactSplitShell_eq_product,Nat.cast_prod,Real.log_prod]
  · linarith only [h]
  · intro p hp
    exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).ne_zero

/-- Convert the archive's real interval [x/2,x) to the integer shell (M/2,M]. -/
theorem dyadicWindow_eq_prefix_difference (b : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    let M := ⌈x⌉₊ - 1
    window b x = (∑ n ∈ range (M+1), b n) - ∑ n ∈ range (M/2+1), b n := by
  let M := ⌈x⌉₊ - 1
  change window b x = (∑ n ∈ range (M+1), b n) - ∑ n ∈ range (M/2+1), b n
  have hceil := Nat.ceil_pos.mpr hx
  have hband : (range (⌊x⌋₊+1)).filter (fun n : ℕ => x/2 ≤ n ∧ (n:ℝ)<x) =
      (range (M+1)).filter (fun n => ¬n ≤ M/2) := by
    ext n
    simp only [mem_filter,mem_range,Nat.lt_succ_iff]
    have hleft : x/2 ≤ (n:ℝ) ↔ ⌈x⌉₊ ≤ 2*n := by
      rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
      push_cast
      rw [mul_comm]
    have hfloor (hn : n < ⌈x⌉₊) : n ≤ ⌊x⌋₊ := Nat.le_floor (Nat.lt_ceil.mp hn).le
    rw [hleft, ← Nat.lt_ceil]
    dsimp [M]
    constructor
    · rintro ⟨_, hl, hr⟩
      constructor <;> omega
    · rintro ⟨hl, hr⟩
      have hn : n < ⌈x⌉₊ := by omega
      exact ⟨hfloor hn, by omega, hn⟩
  have hlow : (range (M+1)).filter (fun n => n ≤ M/2) = range (M/2+1) := by
    ext n
    simp only [mem_filter,mem_range,Nat.lt_succ_iff]
    omega
  have hsum := sum_filter_add_sum_filter_not (range (M+1)) (fun n => n ≤ M/2) b
  rw [hlow] at hsum
  rw [window_eq_sum b hx.le, hband]
  linarith only [hsum]

/-- The score at log cutoff u; it includes the half-line shift of the area theorem. -/
def exactTraceReading (u : ℝ) : ℝ :=
  let M := ⌈Real.exp u⌉₊ - 1
  (Real.log (exactTraceShell M) - 2 * Real.log (exactSplitShell M)) * Real.exp (-(1/2 : ℝ)*u)

theorem exactTraceReading_eq (u : ℝ) :
    exactTraceReading u = logWindow discriminant23PrimeLogWeight (1/2) u := by
  unfold exactTraceReading logWindow
  rw [dyadicWindow_eq_prefix_difference _ (Real.exp_pos u)]
  simp only [exactTraceShell_log, splitShell_log, classWeight_prefix]
  ring

#print axioms exactTraceReading_eq

end
end SuperZetaResearch.LiuComparison
