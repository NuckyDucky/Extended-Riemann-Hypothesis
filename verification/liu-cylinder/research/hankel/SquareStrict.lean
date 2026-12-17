import SquareArithmetic

/-! Infinitely many distinct squared zeros prevent a nonzero polynomial
from killing the entire weighted spectrum. The support statement uses no
positivity assumption. Strict positivity is then conditional on the field
hypothesis. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Complex Polynomial NumberField ArtinPrimitiveRootsConjecture

variable (K : Type) [Field K] [NumberField K]

theorem survives {N : ℕ} {p : ℕ → ℝ} (hn : ∃ i < N, p i ≠ 0) (B : ℝ) :
    ∃ x : ℂ, D K x = 0 ∧ x.re < -B ∧ read N p (node (9/4) x) ≠ 0 := by
  classical
  let P : ℂ[X] := ∑ i ∈ range N, C (p i : ℂ) * X^i
  obtain ⟨j,hj,hp⟩ := hn
  have he : P.coeff j = (p j : ℂ) := by
    simp [P,hj]
  have hP : P ≠ 0 := by
    intro h
    rw [h,coeff_zero] at he
    exact hp (by exact_mod_cast he.symm)
  have hi : Function.Injective (node (9/4)) := by
    intro x y h
    simpa [node] using h
  by_contra! hc
  apply far_zeros K B
  apply ((finite_setOfPred_isRoot hP).preimage hi.injOn).subset
  intro x hx
  change P.eval (node (9/4) x) = 0
  simpa [P,eval_finsetSum,read] using hc x hx.1 hx.2

theorem filter_ne_zero {N : ℕ} {p : ℕ → ℝ} (hn : ∃ i < N, p i ≠ 0) (m : ℕ) :
    ∃ i : Copies K, filtered K N p m i ≠ 0 := by
  obtain ⟨x,hx,hl,hr⟩ := survives K hn 0
  let i : Copies K := ⟨x,⟨0,Nat.pos_of_ne_zero (order_ne_zero K hx)⟩⟩
  have ha : (↑((9:ℝ)/4):ℂ) - x ≠ 0 :=
    sub_ne_zero.mpr fun he => nonzero_squared K (by norm_num) (he.symm ▸ hx)
  have hx' : x ≠ 0 := by intro e; simp [e] at hl
  have hw : weight (9/4) (node (9/4) x) ≠ 0 := by
    rw [show weight (9/4) (node (9/4) x) = -x / ((↑((9:ℝ)/4):ℂ) - x)^2 by
      unfold weight node
      field_simp
      ring]
    exact div_ne_zero (neg_ne_zero.mpr hx') (pow_ne_zero _ ha)
  exact ⟨i,mul_ne_zero (mul_ne_zero hw (pow_ne_zero m (inv_ne_zero ha))) (pow_ne_zero 2 hr)⟩

theorem Q_positive (h : DedekindZetaRH K) {N : ℕ} {p : ℕ → ℝ}
    (hn : ∃ i < N, p i ≠ 0) (m : ℕ) : 0 < Q (9/4) (atTwo K) N p m := by
  obtain ⟨i,hi⟩ := filter_ne_zero K hn m
  have hs : HasSum (fun j => (filtered K N p m j).re) (Q (9/4) (atTwo K) N p m) :=
    Q_series K N p m
  rw [← hs.tsum_eq]
  refine hs.summable.tsum_pos (fun j => ?_) i ?_
  · obtain ⟨v,_,hv,_,h₀⟩ := real_filter K h N p m j
    rw [hv,ofReal_re]
    exact h₀
  · obtain ⟨v,_,hv,_,h₀⟩ := real_filter K h N p m i
    rw [hv,ofReal_re]
    exact h₀.lt_of_ne' fun he => hi (by rw [hv,he,ofReal_zero])

theorem arithmetic_positive (h : DedekindZetaRH K) {N : ℕ} {p : ℕ → ℝ}
    (hn : ∃ i < N, p i ≠ 0) (m : ℕ) : 0 < Q (9/4) (arithmetic K) N p m := by
  rw [adjustment]
  exact add_pos_of_pos_of_nonneg (Q_positive K h hn m) (by positivity)

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.survives
#print axioms FieldTarget.NewtonReview.SquareTest.arithmetic_positive
