import OrbFourTerms29
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose

namespace PrimeOrb.Sum29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset
noncomputable section

variable {w H D k : ℕ}

theorem indexed (P : Polygon 4 w 4) (a b c d : Label w → Msg w)
    (hp : P.Small H) (load : ∀ j, P.web.cost (inc j) ≤ w)
    (nc : Noncrossing (P.web.Fat k)) :
    ∃ n : ℕ, ∃ t : Fin n → Term w, n ≤ 2^k ∧
      (∀ i, (t i).Small (2*H)) ∧ (∀ i, (t i).e = 0) ∧
      ∀ x y z l, P.eval ![a x,b y,c z,d l] = ∑ i, (t i).contract x y z l := by
  obtain ⟨J,inst,t,hc,hs,he,hx⟩ := PolygonTerms29.four_terms P a b c d hp load nc
  let e := (Fintype.equivFin J).symm
  refine ⟨_,fun j => t (e j),hc,fun _ => hs _,fun _ => he _,?_⟩
  intro x y z l
  exact (hx x y z l).trans (e.sum_comp (fun i => (t i).contract x y z l)).symm

variable {I : Type*} [Fintype I] (Q : I → Polygon 4 w 4)
    (a b c d : I → Label w → Msg w)

/-- Enumerate just the terms actually supplied by the individual leaves.
The index equivalence is fixed before choosing the four input labels. -/
theorem varying (K : I → ℕ) (hp : ∀ i, (Q i).Small H)
    (load : ∀ i j, (Q i).web.cost (inc j) ≤ w)
    (nc : ∀ i, Noncrossing ((Q i).web.Fat (K i))) :
    ∃ n : ℕ, ∃ T : Fin n → Term w, n ≤ (∑ i, 2^(K i)) ∧
      (∀ o, (T o).Small (2*H)) ∧ (∀ o, (T o).e = 0) ∧
      ∀ x y z l, (∑ i, (Q i).eval ![a i x,b i y,c i z,d i l]) =
        ∑ o, (T o).contract x y z l := by
  choose n t ht using fun i => indexed (Q i) (a i) (b i) (c i) (d i) (hp i) (load i) (nc i)
  let e := (Fintype.equivFin (Σ i, Fin (n i))).symm
  let L : (Σ i, Fin (n i)) → Term w := fun p => t p.1 p.2
  refine ⟨Fintype.card (Σ i, Fin (n i)),fun o => L (e o),?_,fun o => (ht (e o).1).2.1 (e o).2,
    fun o => (ht (e o).1).2.2.1 (e o).2,?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact sum_le_sum (fun i _ => (ht i).1)
  intro x y z l
  refine Eq.trans ?_ (e.sum_comp (fun p => (L p).contract x y z l)).symm
  rw [Fintype.sum_sigma]
  exact sum_congr rfl (fun i _ => (ht i).2.2.2 x y z l)

/-- A common threshold adds k to the outer exponent budget. -/
theorem uniform (hc : Fintype.card I ≤ 2^D) (hp : ∀ i, (Q i).Small H)
    (load : ∀ i j, (Q i).web.cost (inc j) ≤ w)
    (nc : ∀ i, Noncrossing ((Q i).web.Fat k)) :
    ∃ n : ℕ, ∃ T : Fin n → Term w, n ≤ 2^(D+k) ∧
      (∀ o, (T o).Small (2*H)) ∧ (∀ o, (T o).e = 0) ∧
      ∀ x y z l, (∑ i, (Q i).eval ![a i x,b i y,c i z,d i l]) =
        ∑ o, (T o).contract x y z l := by
  obtain ⟨n,T,hn,ht⟩ := varying Q a b c d (fun _ => k) hp load nc
  refine ⟨n,T,hn.trans ?_,ht⟩
  rw [sum_const,card_univ,Nat.nsmul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ hc

#print axioms indexed
#print axioms varying
#print axioms uniform
end
end PrimeOrb.Sum29
