import SignedPrimePairMotion
import SignedPrimePairRiesz

/-! Sample twice-square endpoints. The score assigned to a long block is
the preceding block's signed mean, so no information after m is required.
Below 8 we keep the original score. -/
namespace FieldTarget.PrimePairs
open Finset Filter DyadicPrimeWindow
open scoped Classical
noncomputable section
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

def squareReading (k : ℕ) : ℝ := blockMean (primeMarks K L) ((k-1)^2) (k^2)

def blockScore (m : ℕ) : ℝ :=
  if 8 ≤ m then squareReading K L (blockIndex m) else score (weight K L) m

theorem square_reading_motion {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V)
    {m : ℕ} (hm : m ∈ cells U V) (h8 : 8 ≤ m) :
    |score (weight K L) m - squareReading K L (blockIndex m)| ≤
      (blockIndex m : ℝ) * (16 * degreeSum K L * V) := by
  let k := blockIndex m
  obtain ⟨hk,_,hl,hr⟩ := block_bounds h8
  change 2 ≤ k at hk
  change 2*k^2 ≤ m at hl
  change m ≤ 2*(k-1)^2 + 8*k at hr
  have ha : 0 < (k-1)^2 := pow_pos (by omega) _
  have hab : (k-1)^2 < k^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  let s := score (weight K L) m
  let R := (k:ℝ) * (16 * degreeSum K L * V)
  have hd : 0 ≤ degreeSum K L := by unfold degreeSum; positivity
  have bound (n : ℕ) (hn : 2*(k-1)^2 ≤ n) (hn' : n < 2*k^2) :
      s - R ≤ tauCell (primeMarks K L) n ∧ tauCell (primeMarks K L) n ≤ s + R := by
    rw [tauCell_eq]
    have hdif : (m:ℝ) ≤ n + 8*(k:ℝ) := by
      exact_mod_cast (show m ≤ n + 8*k by omega)
    have he : |s - score (weight K L) n| ≤ R := by
      refine (field_score_motion K L hu hv hm (show n ≤ m by omega)).trans ?_
      have ht := mul_le_mul_of_nonneg_right
        (show (m:ℝ) - n ≤ 8*(k:ℝ) by linarith only [hdif]) (mul_nonneg hd (hu.trans hv))
      dsimp [R]
      linarith only [ht]
    exact ⟨by linarith only [(abs_le.mp he).2],by linarith only [(abs_le.mp he).1]⟩
  obtain ⟨h1,h2⟩ := block_sandwich _ ha hab bound
  change |s - blockMean (primeMarks K L) ((k-1)^2) (k^2)| ≤ R
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

theorem square_reading_error {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V)
    (m : ℕ) (hm : m ∈ cells U V) :
    (score (weight K L) m - blockScore K L m)^2 ≤
      (m:ℝ) * (16 * degreeSum K L * V)^2 := by
  unfold blockScore
  split
  next h =>
    have he := pow_le_pow_left₀ (abs_nonneg _) (square_reading_motion K L hu hv hm h) 2
    rw [sq_abs,mul_pow] at he
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact_mod_cast (block_bounds h).2.1
  next =>
    rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem square_block_area_error {U V : ℝ} (hu : 0 ≤ U) (hv : U ≤ V) :
    |positiveAreaCellSum (score (weight K L)) (1/2) U V -
      positiveAreaCellSum (blockScore K L) (1/2) U V| ≤
      (1/2 + (16 * degreeSum K L * V)^2) * (V-U) :=
  area_motion _ _ _ hu hv (square_reading_error K L hu hv)

theorem square_block_area_iff :
    CofinalPositiveCellArea (blockScore K L) ↔
      CofinalPositiveCellArea (score (weight K L)) := by
  refine ⟨cofinal_area_transfer _ _ (16 * degreeSum K L) (fun hu hv =>
    square_reading_error K L hu hv), cofinal_area_transfer _ _ (16 * degreeSum K L) ?_⟩
  intro U V hu hv m hm
  rw [sub_sq_comm]
  exact square_reading_error K L hu hv m hm

def PersistentBlockExcess : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t, 0 ≤ U ∧
    Real.exp (κ*U) < positiveAreaCellSum (blockScore K L) (1/2) U ((1+δ)*U)

theorem persistent_block_excess_iff :
    PersistentBlockExcess K L ↔ ¬ CofinalPositiveCellArea (score (weight K L)) := by
  rw [← square_block_area_iff]
  constructor
  · rintro ⟨κ,hk,hk',h⟩ good
    obtain ⟨δ,hd,g⟩ := good κ hk hk'
    obtain ⟨t,ht⟩ := h δ hd
    obtain ⟨U,hU,_,hle⟩ := g t
    exact (ht U hU).2.not_ge hle
  · intro h
    unfold CofinalPositiveCellArea at h
    push Not at h
    obtain ⟨κ,hk,hk',g⟩ := h
    refine ⟨κ,hk,hk',fun δ hd => ?_⟩
    obtain ⟨t,ht⟩ := g δ hd
    refine ⟨max t 0,fun U hU => ?_⟩
    have hu := (le_max_right t (0:ℝ)).trans hU
    exact ⟨hu,ht U ((le_max_left _ _).trans hU) hu⟩

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.square_reading_motion
#print axioms FieldTarget.PrimePairs.square_reading_error
#print axioms FieldTarget.PrimePairs.square_block_area_error
#print axioms FieldTarget.PrimePairs.square_block_area_iff
#print axioms FieldTarget.PrimePairs.persistent_block_excess_iff
