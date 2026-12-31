import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Tactic
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic

/- The prime-field embedding argument for integer casts follows
GaussianClosurePrimeTrace.pow_prime_of_intCast. No weight data are used. -/
namespace PrimeOrb.InertChar31

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]

theorem int_pow (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharP K p]
    (m : ℤ) : (m:K)^p = m := by
  let f := ZMod.castHom (dvd_refl p) K
  have h : f ((m:ZMod p)^p) = f (m:ZMod p) := by rw [ZMod.pow_card]
  simpa only [map_pow,map_intCast] using h

omit [Fact (Nat.Prime p)] [CharP K p] in
theorem conjugate (hp : p%4=3) {r : K} (hr : r^2 = -1) : r^p = -r := by
  have ha : r^4 = 1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hr]; norm_num
  have h : p = 4*(p/4)+3 := by omega
  conv_lhs => rw [h,pow_add,pow_mul,ha,one_pow,one_mul,show (3:ℕ) = 2+1 by decide,pow_succ,hr]
  ring

theorem norm_power (hp : p%4=3) {r : K} (hr : r^2 = -1) (m n : ℤ) :
    ((m:K)+(n:K)*r)^(p+1) = (m:K)^2+(n:K)^2 := by
  rw [pow_succ,add_pow_char,mul_pow,int_pow p K,int_pow p K,conjugate hp hr]
  linear_combination -(n:K)^2*hr

variable [Fintype K] [DecidableEq K]

/-- Transfer using the norm equation, including the zero element. -/
theorem via_norm (hp : p ≠ 2) (hK : Fintype.card K = p^2) (x : K) (y : ZMod p)
    (hn : x^(p+1) = ZMod.castHom (dvd_refl p) K y) :
    quadraticChar K x = quadraticChar (ZMod p) y := by
  let f := ZMod.castHom (dvd_refl p) K
  change x^(p+1) = f y at hn
  have hodd := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr hp
  have he : p^2 / 2 = (p+1)*(p/2) := by
    have h : p = 2*(p/2)+1 := by omega
    have hh : p^2 = 2*((p+1)*(p/2))+1 := by linear_combination (p+1)*h
    omega
  by_cases hx : x = 0
  · have hy : y = 0 := f.injective (by rw [← hn,hx,zero_pow (by omega),map_zero])
    simp [hx,hy]
  have hy : y ≠ 0 := fun e => pow_ne_zero (p+1) hx (hn.trans (by rw [e,map_zero]))
  have h₁ : ringChar K ≠ 2 := by rwa [ringChar.eq K p]
  have h₂ : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [quadraticChar_eq_pow_of_char_ne_two h₁ hx,quadraticChar_eq_pow_of_char_ne_two h₂ hy,
      hK,ZMod.card,he,pow_mul,hn,← map_pow]
  have hiff : f (y^(p/2)) = 1 ↔ y^(p/2) = 1 :=
    ⟨fun h => f.injective (h.trans (map_one f).symm), fun h => by rw [h,map_one]⟩
  simp only [hiff]

theorem inert (hp : p%4=3) (hK : Fintype.card K = p^2) {r : K} (hr : r^2 = -1)
    (m n : ℤ) :
    quadraticChar K ((m:K)+(n:K)*r) =
      quadraticChar (ZMod p) ((m:ZMod p)^2+(n:ZMod p)^2) := by
  apply via_norm (by omega : p ≠ 2) hK
  rw [norm_power hp hr,map_add,map_pow,map_pow,map_intCast,map_intCast]

section
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem norm23 : (-5045155:ZMod 23)^2+(1027708:ZMod 23)^2 = 9 := by decide +kernel

theorem power23 {L : Type*} [Field L] [CharP L 23] {r : L} (hr : r^2 = -1) :
    (-5045155 + 1027708*r)^24 = 9 := by
  have hn := congrArg (ZMod.castHom (dvd_refl 23) L) norm23
  simp only [map_add,map_pow,map_neg,map_ofNat] at hn
  have h := norm_power (p:=23) (by decide) hr (-5045155) 1027708
  simp only [Int.cast_neg,Int.cast_ofNat] at h
  exact h.trans hn

theorem sign23 {L : Type*} [Field L] [CharP L 23] [Fintype L] [DecidableEq L]
    (hL : Fintype.card L = 23^2) {r : L} (hr : r^2 = -1) :
    quadraticChar L (-5045155 + 1027708*r) = 1 := by
  have h := inert (p:=23) (by decide) hL hr (-5045155) 1027708
  simp only [Int.cast_neg, Int.cast_ofNat] at h
  rw [h,norm23,show (9:ZMod 23) = 3^2 by decide]
  exact quadraticChar_sq_one' (by decide)

end
#print axioms int_pow
#print axioms conjugate
#print axioms norm_power
#print axioms via_norm
#print axioms inert
#print axioms norm23
#print axioms power23
#print axioms sign23
end PrimeOrb.InertChar31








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
end

namespace SuperZeta.Hasse
def quartic {R : Type*} [CommRing R] (x v : R) : R :=
  961000*x^4-1039740*x^3*v-1810543*x^2*v^2+644010*x*v^3+1813853*v^4
end SuperZeta.Hasse
namespace SuperZeta.FieldWeights
def branch {K : Type*} [CommRing K] (r x : K) : K :=
  (310+930*r)*(x*x) + (-579-366*r)*x + (277-1318*r)

def branchDisc {K : Type*} [CommRing K] (r : K) : K := -5045155 + 1027708*r

/-- The two signs of the reduction of i recover the original six-coefficient quartic. -/
theorem branch_product {K : Type*} [CommRing K] {r : K} (hr : r^2 = -1) (x : K) :
    branch r x * branch (-r) x = Hasse.quartic x 1 := by
  unfold branch Hasse.quartic
  linear_combination -(930*x^2-366*x-1318)^2 * hr

theorem conjugate_legendre_product (p : ℕ) [Fact p.Prime] (r m n : ℤ)
    (hr : (r : ZMod p)^2 = -1) :
    legendreSym p (m+n*r) * legendreSym p (m+(-n)*r) =
      legendreSym p (m^2+n^2) := by
  rw [← legendreSym.mul]
  unfold legendreSym
  congr 1
  push_cast
  linear_combination -(n : ZMod p)^2 * hr
end SuperZeta.FieldWeights


noncomputable section
namespace PrimeOrb.Branch31
open SuperZeta.FieldWeights SuperZeta.Hasse
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
set_option maxHeartbeats 1350000
set_option maxRecDepth 4950

theorem split (p : ℕ) [Fact p.Prime] (r : ℤ) (hr : (r:ZMod p)^2= -1) :
    legendreSym p (-5045155+1027708*r)*legendreSym p (-5045155-1027708*r) =
    legendreSym p 26509772707289 := by
  have e := conjugate_legendre_product p r (-5045155) 1027708 hr
  norm_num [sub_eq_add_neg] at e ⊢
  exact e

theorem factor_norm {K : Type*} [CommRing K] (x : K) :
    quartic x 1 = (310*x^2-579*x+277)^2+(930*x^2-366*x-1318)^2 := by
  unfold quartic
  ring

theorem reduced {K : Type*} [CommRing K] (h : (23:K)=0) (x : K) :
    quartic x 1 = 14*(x-4)^2*(x^2-2*x+7) := by
  unfold quartic
  linear_combination (41782*x^4-45200*x^3-78743*x^2+28054*x+78795)*h

section
variable {K : Type*} [Field K] [CharP K 23]
private lemma hz : (23:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 23

theorem i_from_j {j : K} (hj : j^2-j+1=0) :
    (20*j-10)^2= -1 ∧ j=12+15*(20*j-10) := by
  constructor
  · linear_combination 400*hj-13*(hz (K:=K))
  · linear_combination (6-13*j)*(hz (K:=K))

theorem discriminant {i : K} (hi : i^2= -1) :
    branchDisc i = (8+10*i)^2 := by
  unfold branchDisc
  linear_combination (-100)*hi + (44676*i-219353)*(hz (K:=K))

theorem factor {i : K} (hi : i^2= -1) (x : K) :
    branch i x = (11+10*i)*(x-4)*(x-(1+12*i)) := by
  unfold branch
  linear_combination (120*(x-4))*hi +
    (13*x^2-28*x+31+i*(40*x^2-8*x-82))*(hz (K:=K))

theorem distinct {i : K} (hi : i^2= -1) :
    11+10*i ≠ 0 ∧ 4 ≠ 1+12*i ∧ 1+12*i ≠ 1+12*(-i) := by
  refine ⟨?_,?_,?_⟩
  · intro e
    have h : (1:K)=0 := by
      linear_combination (5*(11-10*i))*e + 500*hi - 48*(hz (K:=K))
    exact one_ne_zero h
  · intro e
    have h : (1:K)=0 := by
      linear_combination (20*(3+12*i))*e + 2880*hi - 133*(hz (K:=K))
    exact one_ne_zero h
  · intro e
    have z : i = 0 := by linear_combination e - i*(hz (K:=K))
    simp [z] at hi

theorem zeros {i : K} (hi : i^2= -1) (x : K) :
    branch i x=0 ↔ x=4 ∨ x=1+12*i := by
  rw [factor hi]
  simp [sub_eq_zero,(distinct hi).1]

theorem all_roots {i : K} (hi : i^2= -1) (x : K) :
    quartic x 1=0 ↔ x=4 ∨ x=1+12*i ∨ x=1+12*(-i) := by
  have hn : (-i)^2= -1 := by simpa using hi
  rw [← branch_product hi,mul_eq_zero,zeros hi,zeros hn]
  tauto

theorem reversed {i : K} (hi : i^2= -1) :
    (1+12*i)^23 = 1+12*(-i) ∧ (4:K)^23=4 := by
  have he := PrimeOrb.InertChar31.conjugate (p:=23) (by decide) hi
  constructor
  · change frobenius K 23 (1+12*i) = _
    rw [map_add,map_one,map_mul,map_ofNat,frobenius_def,he]
  · exact map_ofNat (frobenius K 23) 4

/-- The first coefficient in the expansion of the branch at x=4+23t. -/
theorem translated {i : K} (hi : i^2= -1) (t : K) :
    127+1901*t+i*(526+7074*t) = 0 ↔ t= -1-2*i := by
  have e : 127+1901*t+i*(526+7074*t) = (15+13*i)*(t-(-1-2*i)) := by
    linear_combination (-26)*hi + (6+82*t+i*(21+307*t))*(hz (K:=K))
  have hn : 15+13*i ≠ 0 := by
    intro eq
    have h : (1:K)=0 := by
      linear_combination (8*(15-13*i))*eq + 1352*hi - 137*(hz (K:=K))
    exact one_ne_zero h
  rw [e,mul_eq_zero,or_iff_right hn,sub_eq_zero]

theorem together [Fintype K] [DecidableEq K] (hk : Fintype.card K=23^2) :
    ∃ j i : K, j^2-j+1=0 ∧ i^2= -1 ∧ j=12+15*i ∧
    quadraticChar K (branchDisc i)=1 ∧ quadraticChar K (branchDisc (-i))=1 ∧
    (∀ x : K, quartic x 1=0 ↔ x=4 ∨ x=1+12*i ∨ x=1+12*(-i)) ∧
    (∀ x : K, x^3-x-1=0 ↔ x=10 ∨ x=3) := by
  letI := ZMod.algebra K 23
  obtain ⟨j,hj⟩ := PrimeOrb.SixthResidue.exists_root hk
  have hi := (i_from_j hj).1
  refine ⟨j,20*j-10,hj,hi,(i_from_j hj).2,PrimeOrb.InertChar31.sign23 hk hi,
      PrimeOrb.InertChar31.sign23 hk (by rw [neg_sq]; exact hi),all_roots hi,?_⟩
  intro x
  have hc : x^3-x-1 = (x-10)^2*(x-3) := by
    linear_combination (x^2-7*x+13)*(hz (K:=K))
  rw [hc,mul_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ)≠0),sub_eq_zero,sub_eq_zero]
end

open TrivSqZeroExt
abbrev F := ZMod 23
abbrev D := DualNumber F

theorem dual (x : D) : quartic x 1 = 0 ↔ fst x = 4 := by
  have h23 : (23:D)=0 := by
    change ((23:ℕ):D)=0
    apply TrivSqZeroExt.ext
    · rw [fst_natCast,fst_zero];exact CharP.cast_eq_zero F 23
    · rw [snd_natCast,snd_zero]
  constructor
  · intro e
    have he : ∀ a : F, quartic a 1 = 0 ↔ a = 4 := by decide
    apply (he _).mp
    let h := fstHom F F F
    have hu := congrArg h e
    unfold quartic at hu ⊢
    simpa only [map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_ofNat,h,fstHom_apply] using hu
  · intro he
    have e : (x-4)^2=0 := by
      have hz : fst (x-4)=0 := by
        rw [fst_sub,he]
        change (4:F)-((4:ℕ):F)=0
        norm_num
      rw [sq]
      apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul,hz]
    rw [reduced h23,e,mul_zero,zero_mul]

theorem dual_count : Nat.card {x:D // quartic x 1 = 0} = 23 := by
  let e : F ≃ {x:D // quartic x 1 = 0} := {
    toFun := fun y => ⟨(4,y), (dual _).mpr rfl⟩
    invFun := fun t => snd t.1
    left_inv := fun _ => rfl
    right_inv := fun t => Subtype.ext (TrivSqZeroExt.ext ((dual _).mp t.2).symm rfl) }
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,ZMod.card]

#print axioms dual
#print axioms dual_count
#print axioms split
#print axioms factor_norm
#print axioms reduced
#print axioms i_from_j
#print axioms discriminant
#print axioms factor
#print axioms distinct
#print axioms zeros
#print axioms all_roots
#print axioms reversed
#print axioms translated
#print axioms together
end PrimeOrb.Branch31
end

section
attribute [local instance 3000] ZMod.decidableEq



namespace SuperZeta.Hasse



end SuperZeta.Hasse
namespace PrimeOrb.QuarticLift31
open SuperZeta.Hasse

def remQ {R : Type*} [CommRing R] (t : R) : R :=
  (127+1901*t+23*310*t^2)^2+(526+7074*t+23*930*t^2)^2

theorem expansion (t : ℤ) :
    quartic (4+23*t) 1=23^2*remQ t := by
  unfold quartic remQ
  ring

lemma base : ∀ a : ZMod 23, quartic a 1=0 ↔ a=4 := by decide
lemma residual : ∀ a : ZMod 23, remQ a ≠ 0 := by decide

lemma red (a : ℤ) : 23 ∣ a ↔ (a:ZMod 23)=0 := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a 23).symm

lemma base_int (x : ℤ) : 23 ∣ quartic x 1 ↔ 23 ∣ x-4 := by
  rw [red,red]
  unfold quartic
  push_cast
  rw [sub_eq_zero]
  exact base _

lemma residual_int (t : ℤ) : ¬23 ∣ remQ t := by
  rw [red]
  unfold remQ
  push_cast
  exact residual _

theorem lift (x : ℤ) :
    (23 ∣ quartic x 1 ↔ 23 ∣ x-4) ∧
    (23^2 ∣ quartic x 1 ↔ 23 ∣ x-4) ∧
    ¬23^3 ∣ quartic x 1 := by
  refine ⟨base_int x,?_,?_⟩
  · constructor
    · intro h
      exact (base_int x).mp (dvd_trans (by norm_num : (23:ℤ) ∣ 23^2) h)
    · rintro ⟨t,ht⟩
      rw [show x=4+23*t by rw [← ht]; ring,expansion]
      exact dvd_mul_right _ _
  · intro h
    obtain ⟨t,ht⟩ := (base_int x).mp (dvd_trans (by norm_num : (23:ℤ) ∣ 23^3) h)
    rw [show x=4+23*t by rw [← ht]; ring,expansion,show (23:ℤ)^3=23^2*23 by ring] at h
    obtain ⟨u,hu⟩ := h
    rw [mul_assoc] at hu
    exact residual_int t ⟨u,mul_left_cancel₀ (by norm_num : (23:ℤ)^2 ≠ 0) hu⟩

theorem mod529 (x : ZMod 529) :
    quartic x 1 = 0 ↔ ZMod.castHom (by decide : 23 ∣ 529) (ZMod 23) x = 4 := by
  let π := ZMod.castHom (by decide : 23 ∣ 529) (ZMod 23)
  have h := (lift (x.val:ℤ)).2.1
  rw [red ((x.val:ℤ)-4),show (23:ℤ)^2=((529:ℕ):ℤ) by norm_num,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have e : (x.val:ZMod 23) = π x := by
    exact (map_natCast π x.val).symm.trans (congrArg π (ZMod.natCast_zmod_val x))
  unfold quartic at h
  push_cast at h
  rw [ZMod.natCast_zmod_val,e,sub_eq_zero] at h
  exact h

#print axioms expansion
#print axioms residual_int
#print axioms lift
#print axioms mod529

end PrimeOrb.QuarticLift31

end
