import DeterminantBudget
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index

/-! # The rank loss at a prime divides the determinant with multiplicity

Reduction modulo p gives a surjection of cokernels. The integral cokernel
of a nonsingular matrix has order |det A|, while the reduced cokernel
has order p^(n-rank). No choice of pivot minor is required.
-/

namespace FieldTarget.DeterminantBudget

open Matrix LinearMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)

theorem det_card (hA : A.det ≠ 0) :
    A.det.natAbs = Nat.card ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) := by
  let e := LinearEquiv.ofInjective A.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hA)
  rw [← LinearMap.det_toLin', Matrix.toLin'_apply']
  exact Submodule.natAbs_det_equiv _ e

omit [DecidableEq ι] in
theorem reduced_card_dvd (p : ℕ) :
    Nat.card ((ι → ZMod p) ⧸ LinearMap.range (A.map (Int.castRingHom (ZMod p))).mulVecLin) ∣
      Nat.card ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) := by
  let f := Int.castRingHom (ZMod p)
  let N := LinearMap.range A.mulVecLin
  let R := LinearMap.range (A.map f).mulVecLin
  let c : (ι → ℤ) →+ (ι → ZMod p) :=
    { toFun := fun x i => f (x i)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let q := (R.mkQ.toAddMonoidHom.comp c).toIntLinearMap
  have h : N ≤ LinearMap.ker q := by
    rintro _ ⟨x,rfl⟩
    change (Submodule.Quotient.mk (c (A.mulVecLin x)) : (ι → ZMod p) ⧸ R) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨f ∘ x, funext (fun i => (f.map_mulVec A x i).symm)⟩
  apply AddSubgroup.card_dvd_of_surjective (f := (N.liftQ q h).toAddMonoidHom)
  intro y
  obtain ⟨x,rfl⟩ := R.mkQ_surjective y
  refine ⟨N.mkQ (fun i => (x i).cast), ?_⟩
  exact congrArg R.mkQ (funext (fun i => ZMod.intCast_zmod_cast (x i)))

/-- A full rank loss at a prime, with no weakening to just one factor. -/
theorem rank_pow_dvd (hA : A.det ≠ 0) (p : ℕ) (hp : Nat.Prime p) :
    (p : ℤ) ^ (Fintype.card ι - (A.map (Int.castRingHom (ZMod p))).rank) ∣ A.det := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let B := A.map (Int.castRingHom (ZMod p))
  let R := LinearMap.range B.mulVecLin
  have hm : Module.finrank (ZMod p) ((ι → ZMod p) ⧸ R) = Fintype.card ι - B.rank := by
    have h := R.finrank_quotient_add_finrank
    rw [Module.finrank_pi] at h
    rw [← Matrix.finrank_range_mulVecLin B]
    exact Nat.eq_sub_of_add_eq h
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, det_card A hA]
  have h := reduced_card_dvd A p
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hm] at h
  exact h

theorem rank_budget (hA : A.det ≠ 0) (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (e : ℕ → ℕ)
    (he : ∀ p ∈ S, e p ≤ Fintype.card ι - (A.map (Int.castRingHom (ZMod p))).rank) :
    ∑ p ∈ S, (e p : ℝ) * Real.log p ≤ Real.log |(A.det : ℝ)| :=
  weighted_log_le S hp e hA fun p h =>
    (pow_dvd_pow _ (he p h)).trans (rank_pow_dvd A hA p (hp p h))

end FieldTarget.DeterminantBudget

#print axioms FieldTarget.DeterminantBudget.det_card
#print axioms FieldTarget.DeterminantBudget.reduced_card_dvd
#print axioms FieldTarget.DeterminantBudget.rank_pow_dvd
#print axioms FieldTarget.DeterminantBudget.rank_budget
