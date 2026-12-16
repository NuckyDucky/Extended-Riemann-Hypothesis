import CylinderRankData
import LiuPaintMatched

/-! Compare the original green-rank cells with Liu's matched rows.
The inputs here are the two arithmetic cell amplitudes. The analytic
Taylor rows used by PaintBlock.field_iff_matched are a separate pair. -/
noncomputable section
namespace FieldTarget.RankPaint
open DyadicPrimeWindow Finset PaintBlock PrimeHorn.InnerPaint.Opening
open scoped Classical ComplexConjugate

def count (m : ℕ) : ℝ := ((m - m / 2 : ℕ) : ℝ)

variable (L : Type*) [Field L] [NumberField L]

def mass (m : ℕ) : ℝ := (Module.finrank ℚ L : ℝ) *
  ∑ p ∈ ((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely L), Real.log p

theorem score (m : ℕ) : centeredSplitPrimeCellScore L m = count m - mass L m := rfl

theorem count_nonneg (m : ℕ) : 0 ≤ count m := Nat.cast_nonneg _

theorem mass_nonneg (m : ℕ) : 0 ≤ mass L m := by
  refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun p hp => Real.log_nonneg ?_)
  have h : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
  exact_mod_cast h.one_lt.le

def plus (m : ℕ) := Real.sqrt (count m) + Real.sqrt (mass L m)
def minus (m : ℕ) := Real.sqrt (count m) - Real.sqrt (mass L m)

def X (m : ℕ) := positive (plus L m : ℂ)
def Y (m : ℕ) := positive (minus L m : ℂ)

theorem rows_nonneg (m : ℕ) (i : Fin 3) : 0 ≤ X L m i ∧ 0 ≤ Y L m i :=
  ⟨positive_entries _ _, positive_entries _ _⟩

theorem product (m : ℕ) : plus L m * minus L m = centeredSplitPrimeCellScore L m := by
  unfold plus minus
  rw [← sq_sub_sq, Real.sq_sqrt (count_nonneg m), Real.sq_sqrt (mass_nonneg L m), score]

theorem gram (m : ℕ) :
    -pair T (X L m) (Y L m) = 18 * centeredSplitPrimeCellScore L m := by
  unfold X Y positive
  rw [radial,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,product]
  ring

theorem oriented (m : ℕ) :
    ∑ i, act D (X L m) i * act D (Y L m) i = 18 * centeredSplitPrimeCellScore L m := by
  rw [cross,gram]

theorem gap (m : ℕ) :
    matched (X L m) (Y L m) - independent (X L m) (Y L m) =
      2 * centeredSplitPrimeCellScore L m := by
  linarith only [difference (X L m) (Y L m),gram L m]

theorem aligned_cell (m : ℕ) :
    aligned (X L m) (Y L m) ↔ mass L m ≤ count m := by
  rw [aligned_iff]
  have h := gap L m
  rw [score] at h
  constructor <;> intro h' <;> linarith only [h,h']

theorem first (x : ℝ) : positive (x:ℂ) 0 = 4 * max x 0 := by
  simp [positive,probe,shifted,phases,Real.norm_eq_abs]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,max_eq_left h]; ring
  · rw [abs_of_nonpos h,max_eq_right h]; ring

theorem first_product (m : ℕ) :
    X L m 0 * Y L m 0 / 16 = max (centeredSplitPrimeCellScore L m) 0 := by
  have h : 0 ≤ plus L m := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  unfold X Y
  have ht := mul_max_of_nonneg (minus L m) 0 h
  rw [mul_zero] at ht
  rw [first,first,max_eq_left h,← product,← ht]
  ring

def cells (U V : ℝ) := Finset.Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊

theorem area (U V : ℝ) : fieldGreenRankArea L U V =
    ∑ m ∈ cells U V, cellWidth U V m * (X L m 0 * Y L m 0 / 16) := by
  rw [fieldGreenRankArea_eq,area_weighted]
  simp only [first_product,cells]

theorem area_gap (U V : ℝ) : fieldGreenRankArea L U V =
    ∑ m ∈ cells U V, cellWidth U V m *
      max ((matched (X L m) (Y L m) - independent (X L m) (Y L m))/2) 0 := by
  rw [fieldGreenRankArea_eq,area_weighted]
  simp only [gap, mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0),cells]

end FieldTarget.RankPaint

#print axioms FieldTarget.RankPaint.oriented
#print axioms FieldTarget.RankPaint.aligned_cell
#print axioms FieldTarget.RankPaint.area
#print axioms FieldTarget.RankPaint.area_gap
