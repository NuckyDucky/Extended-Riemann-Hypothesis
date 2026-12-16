import LiuPaintArea
import LiuAreaSlope

/-! Match the two legs of the finite slope test using the original S3 block.
The baseline on either side can change freely and drops out.
The field theorem below uses the field_iff_quadratic theorem in LiuAreaSlope. -/
noncomputable section
namespace FieldTarget.PaintBlock
open Filter Topology StripCover ArtinPrimitiveRootsConjecture
open PrimeHorn.InnerPaint.Opening
open AreaReview.Scale

def positive (z : ℂ) : Row := probe ‖z‖ z

theorem positive_entries (z : ℂ) (i : Fin 3) : 0 ≤ positive z i := by
  have h := nonnegative ‖z‖ z.re z.im (norm_nonneg _) (by
    rw [Complex.sq_norm,Complex.normSq_apply]; exact le_of_eq (by ring))
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

def matched (x y : Row) := (∑ i, x i * y i) / 3
def independent (x y : Row) := ((∑ i, x i) / 3) * ((∑ j, y j) / 3)

theorem difference (x y : Row) :
    9 * (matched x y - independent x y) = -pair T x y := by
  norm_num [pair,act,T,matched,independent,Fin.sum_univ_three]
  ring

theorem three_rotations (x y : Row) :
    independent x y = (∑ r : Fin 3, matched x (fun i => y (i+r))) / 3 := by
  norm_num [matched,independent,Fin.sum_univ_three]
  ring

theorem test (A B : ℂ) (C : ℝ) (d e : ℝ) :
    let x := probe d B
    let y := probe e (A + (C:ℂ)*B)
    matched x y - independent x y =
      2 * (A.re*B.re + A.im*B.im + C * Complex.normSq B) := by
  dsimp only
  have h := difference (probe d B) (probe e (A + (C:ℂ)*B))
  rw [PaintBlock.radial] at h
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im] at h
  rw [Complex.normSq_apply]
  linear_combination h / 9

variable (K : Type) [Field K] [NumberField K]

def leftRow (m : ℕ) (w : ℂ) : Row :=
  positive ((w-1/2) * paired K m w)

def rightRow (m : ℕ) (w : ℂ) (C : ℝ) : Row :=
  positive (weighted K m w + (C:ℂ)*((w-1/2) * paired K m w))

theorem exact_gap (m : ℕ) (w : ℂ) (C : ℝ) :
    matched (leftRow K m w) (rightRow K m w C) -
      independent (leftRow K m w) (rightRow K m w C) = 2 * quadratic K m w C := by
  unfold leftRow rightRow positive quadratic
  exact test _ _ _ _ _

/-- One constant per box. Truncation lengths can depend on the point. -/
theorem field_iff_matched :
    DedekindZetaRH K ↔ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ rightBox n,
      ∃ᶠ m : ℕ in atTop,
        independent (leftRow K m w) (rightRow K m w C) ≤
          matched (leftRow K m w) (rightRow K m w C) := by
  rw [field_iff_quadratic]
  have h : ∀ m w C, 0 ≤ quadratic K m w C ↔
      independent (leftRow K m w) (rightRow K m w C) ≤
        matched (leftRow K m w) (rightRow K m w C) := by
    intro m w C
    constructor <;> intro hh <;> linarith only [hh,exact_gap K m w C]
  simp only [h]

/-- Keep the reference alignment fixed. Only the average of the two other
alignments enters the comparison. -/
def aligned (x y : Row) : Prop :=
  matched x (fun i => y (i+1)) + matched x (fun i => y (i+2)) ≤ 2 * matched x y

theorem aligned_iff (x y : Row) : aligned x y ↔ independent x y ≤ matched x y := by
  have h := three_rotations x y
  simp only [Fin.sum_univ_three,add_zero] at h
  unfold aligned
  constructor <;> intro hxy <;> linarith only [h,hxy]

theorem field_iff_aligned :
    DedekindZetaRH K ↔ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ rightBox n,
      ∃ᶠ m : ℕ in atTop, aligned (leftRow K m w) (rightRow K m w C) := by
  rw [field_iff_matched]
  simp only [aligned_iff]

theorem area_iff_aligned (d : ℂ → ℝ) :
    PaintArea (mixedThetaEntireReading K) d ↔ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ w ∈ rightBox n, ∃ᶠ m : ℕ in atTop, aligned (leftRow K m w) (rightRow K m w C) :=
  (field_iff_paint K d).symm.trans (field_iff_aligned K)

end FieldTarget.PaintBlock
end
#print axioms FieldTarget.PaintBlock.positive_entries
#print axioms FieldTarget.PaintBlock.three_rotations
#print axioms FieldTarget.PaintBlock.exact_gap
#print axioms FieldTarget.PaintBlock.field_iff_matched
#print axioms FieldTarget.PaintBlock.area_iff_aligned
