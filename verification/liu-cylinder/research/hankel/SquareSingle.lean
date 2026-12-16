import SquareCompression
import SquareStrict
import LiuNewtonCylinder

/-! A single explicit real determinant in each dimension, using only the
local gamma-and-zeta coefficients. No polynomial search, choice of shift,
or zero list appears in its definition. The comparison with prime sums
passes through the field criterion. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter NumberField ArtinPrimitiveRootsConjecture

variable (K : Type) [Field K] [NumberField K]

def delta (n : ℕ) : ℝ := (leading (9/4) (arithmetic K) n).det

theorem field_iff_leading : DedekindZetaRH K ↔ ∀ n, 0 < delta K n := by
  constructor
  · intro h n
    exact (positive_leading (by norm_num : (0:ℝ) < 9/4) (arithmetic K)
      (fun _ _ hn => arithmetic_positive K h hn 2) n).det_pos
  · intro h
    have hd : ∀ n, (leading (9/4) (arithmetic K) n).PosDef :=
      (LiuMoments.H_positive _).mp h
    refine (field_iff_pole K).mpr (fun N p _ => ⟨2,?_⟩)
    exact compress_minor (by norm_num : (0:ℝ) < 9/4) (arithmetic K) N p (hd (N+1))

theorem statement_iff_leading : _root_.ExtendedRiemannHypothesis.Statement ↔
    ∀ (L : Type) [Field L] [NumberField L] (n : ℕ), 0 < delta L n :=
  ⟨fun h L _ _ => (field_iff_leading L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_leading L).mpr (h L))⟩

theorem leading_iff_gram (B : ℕ → ℕ) :
    (∀ n, 0 < delta K n) ↔
    ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∃ᶠ j : ℕ in atTop, Newton.GramLists K B (Newton.center j) (Newton.center j - 1 + δ) :=
  (field_iff_leading K).symm.trans (Newton.field_iff_width K B)

theorem leading_iff_polynomial [IsGalois ℚ K]
    (α : 𝓞 K) (hα : 0 < NumberField.RingOfIntegers.exponent α) :
    (∀ n, 0 < delta K n) ↔
      ∃ᶠ j : ℕ in atTop, Newton.polynomialLists K α (Newton.center j) (Newton.radius j) :=
  (field_iff_leading K).symm.trans (Newton.field_iff_polynomial K α hα)

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.statement_iff_leading
#print axioms FieldTarget.NewtonReview.SquareTest.leading_iff_gram
#print axioms FieldTarget.NewtonReview.SquareTest.leading_iff_polynomial
