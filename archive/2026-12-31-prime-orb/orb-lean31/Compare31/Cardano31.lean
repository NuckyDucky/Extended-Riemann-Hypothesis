import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/- The starting pair is the one in CylinderCubicCorrection.resolvent_pair.
The polynomial identities below work also when two of the roots coincide. -/
namespace PrimeOrb.Cardano31
section Algebra
variable {R : Type*} [CommRing R]
variable (j u v : R)

/-- The two roots other than u+v. Their order fixes the sign of the Vandermonde. -/
def left := (j-1)*u - j*v
def right := (j-1)*v - j*u

theorem sixth (hj : j^2-j+1=0) :
    j*(1-j)=1 ∧ j^3= -1 ∧ (2*j-1)^2= -3 ∧ j^2=j-1 ∧ j^4= -j := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination -hj
  · linear_combination (j+1)*hj
  · linear_combination 4*hj
  · linear_combination hj
  · linear_combination j*(j+1)*hj

theorem rotate (hj : j^2-j+1=0) :
    left j u v = j^2*u + j^4*v ∧ right j u v = j^4*u + j^2*v := by
  obtain ⟨_,_,_,a,b⟩ := sixth j hj
  rw [a,b,left,right]
  constructor <;> ring

theorem symmetric (hj : j^2-j+1=0) :
    left j u v + right j u v = -(u+v) ∧
    left j u v * right j u v = u^2-u*v+v^2 ∧
    left j u v - right j u v = (2*j-1)*(u-v) := by
  unfold left right
  refine ⟨by ring,?_,by ring⟩
  linear_combination -(u-v)^2*hj

theorem factor (hj : j^2-j+1=0) (hp : 3*(u*v)=1) (hs : u^3+v^3=1) (x : R) :
    x^3-x-1 = (x-(u+v))*(x-left j u v)*(x-right j u v) := by
  obtain ⟨h1,h2,_⟩ := symmetric j u v hj
  have h : (x-left j u v)*(x-right j u v) =
      x^2-x*(left j u v + right j u v)+left j u v*right j u v := by ring
  rw [mul_assoc (x-(u+v)),h,h1,h2]
  linear_combination x*hp + hs

theorem orientation (hj : j^2-j+1=0) :
    (u+v-left j u v)*(u+v-right j u v)*(left j u v-right j u v) =
      3*(2*j-1)*(u^3-v^3) := by
  obtain ⟨h1,h2,h3⟩ := symmetric j u v hj
  have h : (u+v-left j u v)*(u+v-right j u v) =
      (u+v)^2-(u+v)*(left j u v+right j u v)+left j u v*right j u v := by ring
  rw [h,h1,h2,h3]
  ring

theorem radial (hp : 3*(u*v)=1) (hs : u^3+v^3=1) :
    27*(u^3-v^3)^2=23 := by
  calc
    _ = 27*(u^3+v^3)^2 - 4*(3*(u*v))^3 := by ring
    _ = 23 := by rw [hs,hp]; ring

theorem discriminant (hj : j^2-j+1=0) (hp : 3*(u*v)=1) (hs : u^3+v^3=1) :
    ((u+v-left j u v)*(u+v-right j u v)*(left j u v-right j u v))^2 = -23 := by
  rw [orientation j u v hj,mul_pow,mul_pow,(sixth j hj).2.2.1]
  linear_combination -(radial u v hp hs)

/-- This is the paired choice over the prime field. The two other choices over
an extension relabel the triple. -/
theorem at23 (h : (23:R)=0) :
    3*((13:R)*13)=1 ∧ (13:R)^3+13^3=1 ∧ (13:R)+13=3 ∧
    left j 13 13=10 ∧ right j 13 13=10 := by
  unfold left right
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination 22*h
  · linear_combination 191*h
  · linear_combination h
  · linear_combination -h
  · linear_combination -h

theorem paired (hj : j^2-j+1=0) (h : (23:R)=0) (x : R) :
    x^3-x-1=(x-3)*(x-10)^2 := by
  obtain ⟨hp,hs,hx,hy,hz⟩ := at23 j h
  rw [factor j 13 13 hj hp hs x,hx,hy,hz]
  ring
end Algebra

section Field
variable {K : Type*} [Field K]
theorem inverse (j : K) (hj : j^2-j+1=0) :
    j⁻¹=1-j ∧ j-j⁻¹=2*j-1 := by
  have e := inv_eq_of_mul_eq_one_right (sixth j hj).1
  exact ⟨e,by rw [e];ring⟩

theorem oriented_radical (j u v r : K) (hj : j^2-j+1=0)
    (h18 : (18:K)≠0) (ha : u^3=(9+r)/18) (hb : v^3=(9-r)/18) :
    3*((u+v-left j u v)*(u+v-right j u v)*(left j u v-right j u v)) =
      (j-j⁻¹)*r := by
  rw [orientation j u v hj,(inverse j hj).2,ha,hb]
  field_simp
  ring

theorem collision_iff (u v : K) (hp : 3*(u*v)=1) (hs : u^3+v^3=1) :
    u^3=v^3 ↔ (23:K)=0 := by
  have e := radial u v hp hs
  have h : (3:K)≠0 := fun z => by simp [z] at hp
  have h27 : (27:K)≠0 := by rw [show (27:K)=3^3 by ring];exact pow_ne_zero 3 h
  rw [← e,mul_eq_zero,or_iff_right h27,pow_eq_zero_iff (by decide : 2 ≠ 0),sub_eq_zero]
end Field

#print axioms sixth
#print axioms rotate
#print axioms symmetric
#print axioms factor
#print axioms orientation
#print axioms radial
#print axioms discriminant
#print axioms at23
#print axioms paired
#print axioms inverse
#print axioms oriented_radical
#print axioms collision_iff
end PrimeOrb.Cardano31
