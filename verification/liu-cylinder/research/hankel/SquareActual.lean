import SquareDeterminant
import SquareLine

/-! One explicit sign condition on Taylor coefficients of the actual entire
function. The normalization at 1/4 uses the known nonzero reading at s=0. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open Metric NumberField ArtinPrimitiveRootsConjecture
variable (K : Type) [Field K] [NumberField K]

def slope (F : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ := logDeriv F (a-z)
def sequence (F : ℂ → ℂ) (a : ℝ) := Newton.coeff (slope F a)

theorem germ_of_entire {F : ℂ → ℂ} (hf : Differentiable ℂ F) {a : ℝ} (ha : F a ≠ 0) :
    Germ F a (sequence F a) := by
  let g := fun z : ℂ => (a:ℂ)-z
  have hg : Differentiable ℂ g := differentiable_const _ |>.sub differentiable_id
  have hc : ContinuousAt (F ∘ g) 0 := (hf.comp hg).continuous.continuousAt
  obtain ⟨R,hR,he⟩ := Metric.mem_nhds_iff.mp
    (hc.eventually_ne (show (F ∘ g) 0 ≠ 0 by simpa [g] using ha))
  have hd : DifferentiableOn ℂ (slope F a) (ball 0 R) := by
    intro z hz
    exact (((hf.deriv.comp hg) z).div ((hf.comp hg) z) (he hz)).differentiableWithinAt
  filter_upwards [ball_mem_nhds (0:ℂ) hR] with z hz
  exact Newton.sum_on_ball hd hz

theorem at_quarter : D K ((1/4:ℝ):ℂ) ≠ 0 := by
  have h := mixedThetaEntireReading_ne_zero_at_zero K
  rw [factorD] at h
  norm_num at h ⊢
  convert h using 2

theorem match_zero (s : ℂ) (hl : 0 < s.re) (hu : s.re < 1)
    (hz : mixedThetaContinuation K s = 0) : D K ((s-1/2)^2) = 0 := by
  have h := (mixedThetaEntireReading_zero_iff K s hl hu).mpr hz
  rwa [factorD] at h

def reading := sequence (D K) (1/4)
theorem germ : Germ (D K) (1/4) (reading K) :=
  germ_of_entire (entireD K) (at_quarter K)

theorem field_of_late (h : Late (1/4) (reading K)) : DedekindZetaRH K :=
  field K (mixedThetaContinuation_isDedekind K) (entireD K) (at_quarter K) (germ K)
    (match_zero K) h

theorem statement_of_late
    (h : ∀ (L : Type) [Field L] [NumberField L], Late (1/4) (reading L)) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  fun L _ _ => (PaintBlock.entire_iff_field L).mpr (field_of_late L (h L))

theorem cylinder_of_late (h : Late (1/4) (reading K)) (B : ℕ → ℕ) :
    ∃ᶠ j : ℕ in atTop, Newton.GramLists K B (Newton.center j) (Newton.radius j) := by
  exact ((Newton.field_iff_finite K B).mp (field_of_late K h)).mono fun j =>
    (Newton.lists_iff_gram K B (Newton.geometry j).1 (Newton.geometry j).2.1).mp

end FieldTarget.NewtonReview.SquareTest
end


#print axioms FieldTarget.NewtonReview.SquareTest.germ
#print axioms FieldTarget.NewtonReview.SquareTest.statement_of_late
#print axioms FieldTarget.NewtonReview.SquareTest.cylinder_of_late
