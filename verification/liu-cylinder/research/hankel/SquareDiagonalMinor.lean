import SquareDiagonal
import Mathlib.Algebra.QuadraticDiscriminant

/-! From a comparison of just Q₂ and Q₀ on polynomials, recover
the missing mixed estimate. This argument only applies the diagonal
hypothesis to polynomial vectors and their translates. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Complex Finset ArtinPrimitiveRootsConjecture

theorem linear_probe (N : ℕ) (p : ℕ → ℝ) (x : ℝ) :
    ∃ u : ℕ → ℝ, ∀ z : ℂ, read (1+N) u z = (x+z) * read N p z := by
  let v := fun i => if i < N then p i else 0
  refine ⟨fun i => x * v i + pad 1 p i, fun z => ?_⟩
  have hv : read (1+N) v z = read N p z := by
    rw [Nat.add_comm,read,sum_range_succ,show v N = 0 by simp [v],ofReal_zero,
      zero_mul,add_zero]
    exact sum_congr rfl fun i hi => by rw [show v i = p i by simp [v,mem_range.mp hi]]
  rw [add_mul]
  calc
    _ = x * read (1+N) v z + read (1+N) (pad 1 p) z := by
      simp only [read,ofReal_add,ofReal_mul,add_mul,Finset.sum_add_distrib,
        Finset.mul_sum,mul_assoc]
    _ = _ := by rw [hv,read_pad,pow_one]

variable (K : Type) [Field K] [NumberField K]

theorem linear_reading (N : ℕ) (p : ℕ → ℝ) (x : ℝ) :
    ∃ u : ℕ → ℝ, (∀ z : ℂ, read (1+N) u z = (x+z) * read N p z) ∧
      Q (9/4) (atTwo K) (1+N) u 0 = Q (9/4) (atTwo K) N p 0 * (x*x) +
        (2 * Q (9/4) (atTwo K) N p 1) * x + Q (9/4) (atTwo K) N p 2 := by
  obtain ⟨u,he⟩ := linear_probe N p x
  refine ⟨u,he,(Q_series K (1+N) u 0).unique ?_⟩
  have h := (((Q_series K N p 0).mul_right (x*x)).add
    (((Q_series K N p 1).mul_left 2).mul_right x)).add (Q_series K N p 2)
  refine h.congr_fun fun i => ?_
  rw [he]
  simp only [pow_zero,pow_one,mul_one,← re_mul_ofReal,← re_ofReal_mul,
    ← add_re]
  push_cast
  congr 1
  ring

theorem minor_of_cap (h : DiagonalCap (arithmetic K)) (N : ℕ) (p : ℕ → ℝ) :
    0 ≤ minor (9/4) (atTwo K) N p 0 := by
  have hh (x : ℝ) : 0 ≤ Q (9/4) (atTwo K) N p 0 * (x*x) +
      (2 * Q (9/4) (atTwo K) N p 1) * x + Q (9/4) (atTwo K) N p 2 := by
    obtain ⟨u,_,he⟩ := linear_reading K N p x
    rw [← he]
    exact cap_positive K h _ _
  have hd := discrim_le_zero hh
  simp only [discrim] at hd
  rw [minor]
  linarith only [hd]

theorem field_iff_diagonal : DedekindZetaRH K ↔ DiagonalCap (arithmetic K) :=
  ⟨cap_of_field K, fun h => (field_iff_minors K).mpr fun N p => ⟨0,minor_of_cap K h N p⟩⟩

theorem statement_iff_diagonal : _root_.ExtendedRiemannHypothesis.Statement ↔
    ∀ (L : Type) [Field L] [NumberField L], DiagonalCap (arithmetic L) :=
  ⟨fun h L _ _ => (field_iff_diagonal L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_diagonal L).mpr (h L))⟩

end FieldTarget.NewtonReview.SquareTest
open FieldTarget.NewtonReview.SquareTest
#print axioms minor_of_cap
#print axioms field_iff_diagonal
#print axioms statement_iff_diagonal
