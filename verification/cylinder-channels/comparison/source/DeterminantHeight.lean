import DeterminantRank
import Mathlib.Analysis.InnerProductSpace.Orientation

/-! # A rank-weighted prime budget bounded by Hadamard height

The integer matrix is fixed across all primes. Hadamard's inequality
is applied to its real rows via the Euclidean volume form.
-/

namespace FieldTarget.DeterminantBudget

open Matrix
open scoped EuclideanSpace

private theorem hadamard_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, Real.sqrt (∑ j, A i j ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (A i)
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  have hm : b.toBasis.toMatrix v = Aᵀ := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    rfl
  rw [b.toBasis.orientation.volumeForm_robust' b, Module.Basis.det_apply, hm, det_transpose] at h
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at h
  exact h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hadamard (A : Matrix ι ι ℝ) :
    |A.det| ≤ ∏ i, Real.sqrt (∑ j, A i j ^ 2) := by
  let e := (Fintype.equivFin ι).symm
  have h := hadamard_fin (A.submatrix e e)
  rw [det_submatrix_equiv_self] at h
  refine h.trans_eq ?_
  rw [← e.prod_comp (fun i => Real.sqrt (∑ j, A i j ^ 2))]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg Real.sqrt (e.sum_comp (fun j => A (e i) j ^ 2))

variable (A : Matrix ι ι ℤ)

/-- The logarithm of the product of the Euclidean row lengths. -/
noncomputable def height : ℝ :=
  ∑ i, Real.log (Real.sqrt (∑ j, (A i j : ℝ) ^ 2))

theorem det_height (hA : A.det ≠ 0) :
    Real.log |(A.det : ℝ)| ≤ height A := by
  have h := hadamard (A.map fun x => (x : ℝ))
  rw [← Int.cast_det] at h
  simp only [Matrix.map_apply] at h
  have hpos : 0 < |(A.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hA)
  have h' := Real.log_le_log hpos h
  rw [Real.log_prod (Finset.prod_ne_zero_iff.mp (hpos.trans_le h).ne')] at h'
  exact h'

theorem rank_height (hA : A.det ≠ 0) (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (e : ℕ → ℕ)
    (he : ∀ p ∈ S, e p ≤ Fintype.card ι - (A.map (Int.castRingHom (ZMod p))).rank) :
    ∑ p ∈ S, (e p : ℝ) * Real.log p ≤ height A :=
  (rank_budget A hA S hp e he).trans (det_height A hA)

theorem singular_of_excess (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (e : ℕ → ℕ)
    (he : ∀ p ∈ S, e p ≤ Fintype.card ι - (A.map (Int.castRingHom (ZMod p))).rank)
    (hx : height A < ∑ p ∈ S, (e p : ℝ) * Real.log p) : A.det = 0 := by
  by_contra hA
  exact hx.not_ge (rank_height A hA S hp e he)

end FieldTarget.DeterminantBudget

#print axioms FieldTarget.DeterminantBudget.hadamard
#print axioms FieldTarget.DeterminantBudget.det_height
#print axioms FieldTarget.DeterminantBudget.rank_height
#print axioms FieldTarget.DeterminantBudget.singular_of_excess
