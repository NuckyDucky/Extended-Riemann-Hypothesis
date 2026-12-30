import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Diagonal orders in a triangular factorization

The finite intermediate group need not be a vector space. In particular
the bound below works for a composite modulus, even with zero divisors.
-/
namespace PrimeOrb.PrivateResidue
open Finset

variable {I J : Type} [Fintype I] [LinearOrder I] [WellFoundedLT I] [Fintype J]

/-- Earlier coordinates are decoded before later ones. -/
theorem triangular {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    (A : I → G) (D : I → G →+ H) (tri : ∀ i j, i < j → D i (A j) = 0) :
    (∏ i, addOrderOf (D i (A i))) ≤ Fintype.card G := by
  classical
  let X := ∀ i, Fin (addOrderOf (D i (A i)))
  let f : X → G := fun x => ∑ i, (x i).val • A i
  have inj : Function.Injective f := by
    intro x y eq
    funext i
    have wf : WellFounded (fun a b : I => a < b) := wellFounded_lt
    induction i using WellFounded.induction wf with
    | h i ih =>
      have he := congrArg (D i) eq
      simp only [f,map_sum,map_nsmul] at he
      rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => (y j).val • D i (A j))
        (mem_univ i)] at he
      have tail : (∑ j ∈ univ.erase i, (x j).val • D i (A j)) =
          ∑ j ∈ univ.erase i, (y j).val • D i (A j) := by
        refine sum_congr rfl fun j hj => ?_
        rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with lt | gt
        · rw [ih j lt]
        · simp [tri i j gt]
      rw [tail] at he
      exact Fin.ext (nsmul_injOn_Iio_addOrderOf (x i).isLt (y i).isLt (add_left_cancel he))
  simpa [X,Fintype.card_pi] using Fintype.card_le_of_injective f inj

/-- A shared cut through J labels bounds the product of all residue orders. -/
theorem residues {g : ℕ} [NeZero g] (L : I → J → ZMod g) (R : J → I → ZMod g)
    (tri : ∀ i j, i < j → (∑ k, L i k * R k j) = 0) :
    (∏ i, addOrderOf (∑ k, L i k * R k i)) ≤ g ^ Fintype.card J := by
  classical
  let D : I → (J → ZMod g) →+ ZMod g := fun i => {
    toFun := fun x => ∑ k, L i k * x k
    map_zero' := by simp
    map_add' := by intro x y; simp [mul_add,sum_add_distrib]
  }
  have h := triangular (fun j k => R k j) D tri
  rw [Fintype.card_fun, ZMod.card] at h
  exact h

/-- The integer diagonal need not have a fixed sign. -/
theorem private_divisors {g : ℕ} [NeZero g] (L : I → J → ℤ) (R : J → I → ℤ)
    (tri : ∀ i j, i < j → (g : ℤ) ∣ (∑ k, L i k * R k j)) :
    (∏ i, g / g.gcd (∑ k, L i k * R k i).natAbs) ≤ g ^ Fintype.card J := by
  have ht (i j : I) (h : i < j) : (∑ k, (L i k : ZMod g) * R k j) = 0 := by
    simpa only [Int.cast_sum,Int.cast_mul] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ k, L i k * R k j) g).mpr (tri i j h)
  have base := residues (fun i k => (L i k : ZMod g)) (fun k j => (R k j : ZMod g)) ht
  refine le_trans ?_ base
  apply le_of_eq
  refine prod_congr rfl fun i _ => ?_
  have eq (z : ℤ) : g / g.gcd z.natAbs = addOrderOf (z : ZMod g) := by
    cases z with
    | ofNat n => simpa using (ZMod.addOrderOf_coe n (NeZero.ne g)).symm
    | negSucc n =>
        rw [Int.cast_negSucc,addOrderOf_neg]
        exact (ZMod.addOrderOf_coe (n+1) (NeZero.ne g)).symm
  simpa only [Int.cast_sum,Int.cast_mul] using eq (∑ k, L i k * R k i)

end PrimeOrb.PrivateResidue

#print axioms PrimeOrb.PrivateResidue.triangular
#print axioms PrimeOrb.PrivateResidue.residues
#print axioms PrimeOrb.PrivateResidue.private_divisors
