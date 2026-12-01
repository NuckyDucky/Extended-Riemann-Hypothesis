import SexticExactTraceWindow
import Discriminant23PrimeAreaClosure

/-! The two signed areas of the discriminant −23 class factor, expressed
by two integer gcd calculations at each cutoff. -/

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

/-- The sign whose area is smaller may vary between windows. -/
def exactTraceSmallerArea (δ U : ℝ) : ℝ :=
  min (windowPositiveArea exactTraceReading 0 δ U)
    (windowPositiveArea (fun u => -exactTraceReading u) 0 δ U)

theorem exactTraceSmallerArea_eq (δ U : ℝ) :
    exactTraceSmallerArea δ U = discriminant23SmallerPrimeArea δ U := by
  rw [exactTraceSmallerArea, discriminant23SmallerPrimeArea, funext exactTraceReading_eq]

def CofinalExactTraceArea : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
    exactTraceSmallerArea δ U ≤ Real.exp (κ*U)

theorem sexticRH_of_mod23_and_exactTraceArea
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hArea : CofinalExactTraceArea) : DedekindZetaRH L23 := by
  apply discriminant23_dedekindRH_of_cofinal_prime_areas
    (dedekindZetaRH_of_cyclotomic_embedding 23 F23 discriminant23_cyclotomicEmbedding hD)
  simpa only [CofinalExactTraceArea,exactTraceSmallerArea_eq] using hArea

theorem paintedSextic_ne_zero_of_exactTraceArea {D : Set ℂ} {Address : Type*}
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hArea : CofinalExactTraceArea) (chart : D ≃ Address) (w : D)
    (hlo : 1/2 < w.val.re) (hhi : w.val.re < 1) :
    paintedCompletedQuotient F23 L23 chart (chart w) ≠ 0 := by
  rw [paintedSextic_quotient_eq_class_square hD chart w hlo hhi]
  apply pow_ne_zero
  intro hz
  have hRH := sexticRH_of_mod23_and_exactTraceArea hD hArea
  exact hlo.ne' ((discriminant23_dedekindRH_iff_character_of_dirichlet_mod23 hD).mp hRH w.val
    ((by norm_num : (0:ℝ)<1/2).trans hlo) hhi hz)

open Metric SuperZeta.StirlingCorrection

/-- A local alternative at the same address. One signed Dottie boundary suffices
for its disk; only characters of modulus 23 supply the quadratic denominator. -/
theorem classFold_ne_zero_of_painted_dottie_boundary {D : Set ℂ} {Address : Type*}
    (hD : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (chart : D ≃ Address) {T margin : ℝ} {n : ℕ} {W : ℂ → ℂ}
    (hDisk : closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n) ⊆ D)
    (hW : DifferentiableOn ℂ W (closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)))
    (hm : 0 < margin)
    (hSign : ∀ z (hz : z ∈ sphere (dottieScaledRightCenter T n) (dottieScaledRadius n)),
      (W z * paintedCompletedQuotient F23 L23 chart (chart ⟨z,hDisk (sphere_subset_closedBall hz)⟩)).im
        ≤ -margin)
    {w : ℂ} (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    discriminant23CharacterFold w ≠ 0 := by
  have hEdge : ∀ z ∈ sphere (dottieScaledRightCenter T n) (dottieScaledRadius n),
      (W z * discriminant23CharacterFold z ^ 2).im ≤ -margin := by
    intro z hz
    have hStrip := dottieScaledRightDisk_strip (sphere_subset_closedBall hz)
    have h := hSign z hz
    rw [paintedSextic_quotient_eq_class_square hD chart _ hStrip.1 hStrip.2] at h
    exact h
  have hNonzero := dottie_disk_nonzero_of_local_signed_boundary
    (hW.mul (discriminant23CharacterFold_differentiable.pow 2).differentiableOn) hm hEdge hw
  intro hz
  apply hNonzero
  simp [hz]

#print axioms dyadicWindow_eq_prefix_difference
#print axioms exactTraceReading_eq
#print axioms exactTraceSmallerArea_eq
#print axioms sexticRH_of_mod23_and_exactTraceArea
#print axioms paintedSextic_ne_zero_of_exactTraceArea
#print axioms classFold_ne_zero_of_painted_dottie_boundary

end
end SuperZetaResearch.LiuComparison
