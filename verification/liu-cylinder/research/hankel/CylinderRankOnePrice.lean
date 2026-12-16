import CylinderRankEnclosure

/-! Choose cells using only Newton moments. On that set one ordinary
and one marked reading suffice. This is the original signed coefficient,
including the relative orientation, before clipping the cells. -/
noncomputable section
namespace FieldTarget.RankPaint
open Finset NumberField DyadicPrimeWindow NewtonReview.SquareTest.Carry
open PrimeHorn.InnerPaint.Opening PaintBlock
open scoped Classical

variable (L : Type) [Field L] [NumberField L]

def reading (t : ℕ) (U V C : ℝ) :=
  (jet (cellForm L (active L t U V) U V C) base (mark 1)).snd

theorem reading_eq (t : ℕ) (U V C : ℝ) :
    let S := active L t U V
    reading L t U V C = other L S U V - raw L S U V := by
  dsimp only [reading,cellForm]
  rw [(painted _ _ _ _).2,← two_readings]
  ring

theorem reading_oriented (t : ℕ) (U V C : ℝ) :
    18 * reading L t U V C =
      ∑ m ∈ active L t U V, cellWidth U V m *
        ∑ i, act D (X L m) i * act D (Y L m) i := by
  have hs : active L t U V ⊆ cells U V := filter_subset _ _
  rw [reading,fresh_reading L hs,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [oriented,mul_left_comm]

theorem reading_le (t : ℕ) (U V C : ℝ) :
    reading L t U V C ≤ fieldGreenRankArea L U V := by
  have hs : active L t U V ⊆ cells U V := filter_subset _ _
  rw [reading_eq]
  exact sub_le_iff_le_add'.mpr ((window_iff_other L U V _).mp le_rfl _ hs)

theorem split_le_target (S : Finset ℕ) (U V : ℝ) :
    (Module.finrank ℚ L : ℝ) * LiuDifference.splitMass L (primes V) (kernel S U V)
      ≤ target L S U V := by
  rw [LiuDifference.splitMass,mul_sum,target]
  refine sum_le_sum fun p _ => ?_
  by_cases h : LiuPrime.Split L p
  · rw [ite_eq_left h,(singles_iff L p).mpr ((old_split_iff L p).mpr h)]
  · rw [ite_eq_right h,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (kernel_nonneg _ _ _ _)

theorem reading_lower {t : ℕ} (ht : 0 < t) {U V : ℝ} (hu : 4 ≤ U) (C : ℝ) :
    momentArea L t U V < reading L t U V C + 1 := by
  have hs : active L t U V ⊆ cells U V := filter_subset _ _
  rw [reading_eq,active_eq]
  rw [← two_readings,signal]
  linarith only [(subset_error L ht hu hs).2,split_le_target L (active L t U V) U V]

theorem reading_price (t : ℕ) (U V C : ℝ) {E : ℝ} (he : 0 ≤ E) :
    priceBound L (active L t U V) U V C E ↔ reading L t U V C ≤ E := by
  rw [price_iff L _ _ _ _ he,reading_eq]
  exact sub_le_iff_le_add'.symm

variable [IsGalois ℚ L]

theorem reading_enclosure {t : ℕ} (ht : 0 < t) {U V : ℝ} (hu : 4 ≤ U)
    (hd : 2*((discr L).natAbs:ℝ) ≤ U) (C : ℝ) :
    reading L t U V C ≤ fieldGreenRankArea L U V ∧
      fieldGreenRankArea L U V < reading L t U V C + 1 :=
  ⟨reading_le L t U V C,(area_enclosure L ht hu hd).1.trans_lt (reading_lower L ht hu C)⟩

/-- A single choice of cells gives the original cofinal condition.
There is no universal quantification over subsets in this test. -/
theorem cofinal_iff_one_price {t : ℕ} (ht : 0 < t) (C : ℝ) :
    Cofinal L ↔ ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ,
      ∃ U ≥ U₀, 0 ≤ U ∧
        priceBound L (active L t U ((1+δ)*U)) U ((1+δ)*U) C (Real.exp (κ*U)) := by
  simp only [reading_price L _ _ _ _ (Real.exp_pos _).le]
  constructor
  · intro h κ hκ hκ'
    obtain ⟨δ,hδ,h⟩ := h κ hκ hκ'
    refine ⟨δ,hδ,fun U₀ => ?_⟩
    obtain ⟨U,hU,hu,h⟩ := h U₀
    exact ⟨U,hU,hu,(reading_le L _ _ _ _).trans h⟩
  · intro h κ hκ hκ'
    obtain ⟨δ,hδ,h⟩ := h (κ/2) (by positivity) (by linarith)
    refine ⟨δ,hδ,fun U₀ => ?_⟩
    obtain ⟨U,hU,hu,h⟩ := h (max U₀ (max 4 (max (2*((discr L).natAbs:ℝ)) (2/κ))))
    simp only [max_le_iff] at hU
    obtain ⟨hU,h₄,hd,hκU⟩ := hU
    refine ⟨U,hU,hu,?_⟩
    exact (reading_enclosure L ht h₄ hd C).2.le.trans
      ((add_le_add h le_rfl).trans (unit_absorbed hκ hκU))

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms reading_oriented
#print axioms reading_lower
#print axioms reading_enclosure
#print axioms cofinal_iff_one_price
