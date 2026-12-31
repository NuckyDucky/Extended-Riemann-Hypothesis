import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Tactic
noncomputable section
open Polynomial
namespace PrimeOrb.SixthResidue
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
theorem base : ∀ j : ZMod 23, j^2-j+1≠0 := by decide

variable {K : Type*} [Field K]
lemma identities {j : K} (h : j^2-j+1=0) :
    j^3= -1 ∧ j^23=j⁻¹ ∧ j+j^23=1 ∧ j*j^23=1 ∧ (j^23)^23=j ∧ (j^23)^2-j^23+1=0 := by
  have hc : j^3= -1 := by linear_combination (j+1)*h
  have hm : j*j^23=1 := by
    rw [← pow_succ',show 23+1=3*8 by decide,pow_mul,hc]; norm_num
  have hn := left_ne_zero_of_mul_eq_one hm
  have he : j^23=1-j := mul_left_cancel₀ hn (by rw [hm]; linear_combination h)
  refine ⟨hc,eq_inv_of_mul_eq_one_right hm,?_,hm,?_,?_⟩
  · rw [he]; ring
  · rw [← pow_mul,show 23*23=3*176+1 by decide,pow_succ,pow_mul,hc]; norm_num
  · rw [he]; linear_combination h

variable [Fintype K]
set_option maxHeartbeats 800000 in
lemma exists_root [Algebra (ZMod 23) K] (hk : Fintype.card K=23^2) :
    ∃ j : K, j^2-j+1=0 := by
  let g : (ZMod 23)[X] := X^2-X+1
  have hd : g.natDegree=2 := by unfold g; compute_degree!
  have hi : Irreducible g := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
    intro j h
    exact base j (by simpa [g,IsRoot] using h)
  have he := (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=2)).mp (by rw [hd])
  rw [Nat.card_eq_fintype_card,ZMod.card,← hk] at he
  have hdiv := Polynomial.map_dvd (algebraMap (ZMod 23) K) he
  have hx : (X ^ Fintype.card K - X : (ZMod 23)[X]) ≠ 0 :=
    X_pow_sub_X_ne_zero (Fintype.one_lt_card (α:=K))
  have hs := (FiniteField.splits_X_pow_card_sub_X 23 (K:=K)).of_dvd (Polynomial.map_ne_zero hx) hdiv
  obtain ⟨j,hj⟩ := hs.exists_eval_eq_zero (by
    intro h
    have e := natDegree_eq_of_degree_eq_some (n:=0) h
    rw [natDegree_map,hd] at e
    contradiction)
  exact ⟨j,by simpa [g] using hj⟩

theorem trace_norm [Algebra (ZMod 23) K] (hk : Fintype.card K=23^2)
    {j : K} (h : j^2-j+1=0) :
    Algebra.trace (ZMod 23) K j=1 ∧ Algebra.norm (ZMod 23) j=1 := by
  have hdim : Module.finrank (ZMod 23) K=2 := by
    rw [Module.card_eq_pow_finrank (K:=ZMod 23),ZMod.card] at hk
    exact Nat.pow_right_injective (by decide : 1<23) hk
  obtain ⟨_,_,ht,hn,_⟩ := identities h
  constructor
  · apply (algebraMap (ZMod 23) K).injective
    rw [map_one,FiniteField.algebraMap_trace_eq_sum_pow,hdim,Nat.card_eq_fintype_card,ZMod.card]
    simpa [Finset.sum_range_succ] using ht
  · apply (algebraMap (ZMod 23) K).injective
    rw [map_one,FiniteField.algebraMap_norm_eq_prod_pow,hdim,Nat.card_eq_fintype_card,ZMod.card]
    simpa [Finset.prod_range_succ] using hn

theorem pair (hk : Fintype.card K=23^2) :
    ∃ j : K, j≠j^23 ∧ j^3= -1 ∧ j^23=j⁻¹ ∧ (j^23)^23=j ∧
      j+j^23=1 ∧ j*j^23=1 ∧ ∀ x : K, x^2-x+1=0 ↔ x=j ∨ x=j^23 := by
  letI : CharP K 23 := charP_of_card_eq_prime_pow hk
  letI := ZMod.algebra K 23
  obtain ⟨j,h⟩ := exists_root hk
  obtain ⟨hc,hi,ht,hn,hr,_⟩ := identities h
  refine ⟨j,?_,hc,hi,hr,ht,hn,?_⟩
  · intro e
    rw [← e] at ht
    have h3 : (3:K)=0 := by linear_combination 4*h - (2*j-1)*ht
    exact (by decide : ¬23 ∣ 3) ((CharP.cast_eq_zero_iff K 23 3).mp (by simpa using h3))
  · intro x
    have he : x^2-x+1=(x-j)*(x-j^23) := by linear_combination x*ht - hn
    rw [he,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem cubic (hk : Fintype.card K=23^2) :
    (10:K) ≠ 3 ∧ (∀ x : K, x^3-x-1=0 ↔ x=10 ∨ x=3) ∧
      (∀ x : K, x^3-x-1=0 → x^23=x) := by
  letI : CharP K 23 := charP_of_card_eq_prime_pow hk
  have hz : (23:K)=0 := by simpa using CharP.cast_eq_zero K 23
  have he (x : K) : x^3-x-1=0 ↔ x=10 ∨ x=3 := by
    have hf : x^3-x-1=(x-10)^2*(x-3) := by linear_combination (x^2-7*x+13)*hz
    rw [hf,mul_eq_zero,pow_eq_zero_iff (by decide : 2≠0),sub_eq_zero,sub_eq_zero]
  refine ⟨?_,he,?_⟩
  · intro h
    exact one_ne_zero (α:=K) (by linear_combination 33*h-10*hz)
  · intro x hx
    rcases (he x).mp hx with rfl|rfl
    · exact (map_ofNat (frobenius K 23) 10)
    · exact (map_ofNat (frobenius K 23) 3)

#print axioms base
#print axioms identities
#print axioms trace_norm
#print axioms pair
#print axioms cubic

end PrimeOrb.SixthResidue
