import SquareDetect
/-! A single arithmetic task for the shifted two-row determinants and a
separate check on the individual unfiltered coefficients. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open Metric NumberField ArtinPrimitiveRootsConjecture

theorem nonpositive {D : ℂ → ℂ} {b : ℕ → ℂ} {a : ℝ}
    (hD : Differentiable ℂ D) (hn : ∀ t : ℝ, a ≤ t → D t ≠ 0) (hs : Germ D a b)
    (h : Minors a b) (h' : Unfiltered a b) (x : ℂ) (hx : D x = 0) :
    x.im = 0 ∧ x.re ≤ 0 := by
  have ha := hn a le_rfl
  have hreal (y : ℂ) (hy : D y = 0) : y.im = 0 ∧ y.re < a := by
    have hi := all_real hD ha hs h y hy
    refine ⟨hi,lt_of_not_ge fun hg => hn y.re hg ?_⟩
    rw [show (y.re:ℂ) = y from Complex.ext rfl hi.symm,hy]
  obtain ⟨hi,hlt⟩ := hreal x hx
  refine ⟨hi,?_⟩
  have hd := sub_pos.mpr hlt
  have ht : LocalSeries D a (fun n => -b n) := by
    filter_upwards [hs] with z hz
    simpa only [neg_mul] using hz.neg
  obtain ⟨s,w,hx',hw,ht'⟩ := finite_part hD ha hd ht
  have hx0 : x ∈ s := by
    apply (hx' x).mpr
    refine ⟨?_,hx⟩
    rw [mem_closedBall,dist_comm,dist_eq_norm,show (a:ℂ)-x = ((a-x.re:ℝ):ℂ) by
      apply Complex.ext <;> simp [hi],Complex.norm_of_nonneg hd.le]
  refine unfiltered_detect hd hw ht' h' hx0 rfl ?_
  intro y hy
  obtain ⟨hyb,hyz⟩ := (hx' y).mp hy
  obtain ⟨hi',hlt'⟩ := hreal y hyz
  refine ⟨hi',?_,hlt'⟩
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hyb
  have he := (Complex.re_le_norm _).trans hyb
  rw [Complex.sub_re,Complex.ofReal_re] at he
  linarith

variable (K : Type) [Field K] [NumberField K]

theorem field_of_separate (h : Minors (9/4) (atTwo K)) (h' : Unfiltered (9/4) (atTwo K)) :
    DedekindZetaRH K := by
  have hn := nonzero_squared K (by norm_num : (1:ℝ)/4 ≤ 9/4)
  rw [dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind K)]
  intro s hl hr hz
  exact line_of_square (nonpositive (entireD K)
    (fun t ht => nonzero_squared K (by linarith)) (germ_of_entire (entireD K) hn)
    h h' _ (match_zero K s hl hr hz))

theorem statement_of_separate
    (h : ∀ (L : Type) [Field L] [NumberField L], Minors (9/4) (atTwo L))
    (h' : ∀ (L : Type) [Field L] [NumberField L], Unfiltered (9/4) (atTwo L)) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  fun L _ _ => (PaintBlock.entire_iff_field L).mpr (field_of_separate L (h L) (h' L))

end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.nonpositive
#print axioms FieldTarget.NewtonReview.SquareTest.statement_of_separate
