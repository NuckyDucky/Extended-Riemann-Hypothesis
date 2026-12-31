import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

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


