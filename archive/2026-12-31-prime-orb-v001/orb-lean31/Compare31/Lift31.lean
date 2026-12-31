import Discriminant23RamifiedPrime
import DedekindDiscriminant23NormForms
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.Frobenius

/- RamifiedRing31/RamifiedRing31.lean -/
noncomputable section
namespace PrimeOrb.RamifiedRing31
open FieldTarget NumberField
open scoped NumberField
local notation "O" => 𝓞 (discriminant23QuadraticSubfield : Type)
local notation "s" => discriminant23RamifiedGenerator
local notation "ω" => discriminant23Omega
set_option maxHeartbeats 1500000
def I : Ideal O := Ideal.span {(23 : O)}
abbrev R := O ⧸ I
def π : O →+* R := Ideal.Quotient.mk I
def ε : R := π s

theorem mod23 : (23 : R) = 0 := by
  rw [← map_ofNat π 23]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))

theorem square : ε ^ 2 = 0 := by
  rw [ε,← map_pow,discriminant23_ramifiedGenerator_sq,map_neg,map_ofNat,mod23,neg_zero]

theorem survives : ε ≠ 0 := by
  intro h
  have hm : s ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
  have hn : s ≠ 0 := by
    intro hs
    have hh := discriminant23_ramifiedGenerator_sq
    rw [hs] at hh
    norm_num at hh
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp hm
  have hi : s * 1 = s * (s * (-x)) := by
    rw [← mul_assoc,← pow_two,discriminant23_ramifiedGenerator_sq,neg_mul_neg,mul_one]
    exact hx
  have ht := mul_left_cancel₀ hn hi
  apply discriminant23RamifiedPrime.isPrime.ne_top
  rw [discriminant23_ramifiedPrime_asIdeal,Ideal.eq_top_iff_one,Ideal.mem_span_singleton]
  exact ⟨-x,ht⟩

theorem units : IsUnit (2:R) ∧ IsUnit (4:R) ∧ IsUnit (8:R) := by
  refine ⟨isUnit_iff_exists_inv.mpr ⟨12,?_⟩, isUnit_iff_exists_inv.mpr ⟨6,?_⟩, isUnit_iff_exists_inv.mpr ⟨3,?_⟩⟩ <;>
    linear_combination mod23

theorem eight : (8:R) * ε ≠ 0 := by
  intro h
  have h' := congrArg (fun z : R => 3 * z) h
  apply survives
  change 3 * (8 * ε) = 3 * 0 at h'
  linear_combination h' - ε * mod23

def conjugate : O →+* O := discriminant23ResidueHom (1 - ω)
  (by linear_combination discriminant23Omega_sq)

theorem omega_image : conjugate ω = 1 - ω := by
  simpa [conjugate] using (discriminant23ResidueHom_apply
    (r := 1 - ω) (by linear_combination discriminant23Omega_sq) 0 1)

theorem conjugate_twice (x : O) : conjugate (conjugate x) = x := by
  obtain ⟨a,b,rfl⟩ : ∃ a b : ℤ, x = (a:O) + b * ω :=
    ⟨_,_,discriminant23Integers_coordinates x⟩
  simp [omega_image]

def bar : R →+* R := Ideal.Quotient.lift I (π.comp conjugate) (by
  intro x hx
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hx
  rw [hy,map_mul,map_ofNat,mod23,zero_mul])

theorem bar_mk (x : O) : bar (π x) = π (conjugate x) := rfl

theorem involution (x : R) : bar (bar x) = x := by
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective x
  change π y = x at hy
  rw [← hy,bar_mk,bar_mk,conjugate_twice]

theorem flip : bar ε = -ε := by
  have hc : conjugate s = -s := by
    rw [discriminant23RamifiedGenerator,map_sub,map_mul,map_ofNat,map_one,omega_image]
    ring
  rw [ε,bar_mk,hc,map_neg]

theorem distinct : bar ε ≠ ε := by
  rw [flip]
  intro h
  apply eight
  linear_combination -4 * h

#print axioms distinct
#print axioms mod23
#print axioms square
#print axioms survives
#print axioms units
#print axioms eight
#print axioms involution
#print axioms flip
end PrimeOrb.RamifiedRing31
end

/- Compare31/Cardano31.lean -/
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

/- Compare31/Lift.lean.in -/
noncomputable section
namespace PrimeOrb.Lift31
open PrimeOrb.Cardano31
set_option maxHeartbeats 1200000

section Local
variable {S : Type*} [CommRing S]
variable (e : S) (c : (23:S)=0) (he : e^2=0)
include c he

theorem product (x : S) :
    x^3-x-1=(x-3)*(x-(10+4*e))*(x-(10-4*e)) := by
  linear_combination (x^2-7*x+13)*c + 16*(x-3)*he

theorem orient :
    (3-(10+4*e))*(3-(10-4*e))*((10+4*e)-(10-4*e))=e := by
  linear_combination 17*e*c - 128*e*he

theorem all_lifts (a : S) : (10+a*e)^3-(10+a*e)-1=0 := by
  linear_combination (43 + 13*a*e)*c + (30*a^2+a^3*e)*he

omit he in
theorem unique (y z : S) (hs : 3+y+z=0) (hp : 3*y+3*z+y*z= -1)
    (ho : (3-y)*(3-z)*(y-z)=e) : y=10+4*e ∧ z=10-4*e := by
  have h1 : y+z=20 := by linear_combination hs-c
  have h2 : (3-y)*(3-z)=3 := by linear_combination hp-6*hs+c
  rw [h2] at ho
  constructor
  · linear_combination 4*ho + 12*h1 - (y-10)*c
  · linear_combination -4*ho + 12*h1 - (z-10)*c

/-- The Cardano pair at first order. 14(2j−1) is an inverse of
6(2j−1) in characteristic 23. The orientation specifies the sign. -/
theorem first_order (j : S) (hj : j^2-j+1=0) :
    let u := 13+14*(2*j-1)*e
    let v := 13-14*(2*j-1)*e
    3*(u*v)=1 ∧ u^3+v^3=1 ∧ u+v=3 ∧ left j u v=10+4*e ∧ right j u v=10-4*e := by
  let a := 14*(2*j-1)*e
  have ha : a^2=0 := by unfold a; rw [mul_pow,he,mul_zero]
  have ht : (2*j-1)*a=4*e := by
    unfold a
    linear_combination 14*e*(sixth j hj).2.2.1 - 2*e*c
  change 3*((13+a)*(13-a))=1 ∧ (13+a)^3+(13-a)^3=1 ∧
    13+a+(13-a)=3 ∧ left j (13+a) (13-a)=10+4*e ∧ right j (13+a) (13-a)=10-4*e
  unfold left right
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination 22*c - 3*ha
  · linear_combination 191*c + 78*ha
  · linear_combination c
  · linear_combination ht-c
  · linear_combination -ht-c
end Local

open PrimeOrb.RamifiedRing31
local instance : Nontrivial R := ⟨⟨ε,0,survives⟩⟩
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
local instance : CharP R 23 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 23)).mpr
  (by simpa only [Nat.cast_ofNat] using mod23)
def y : R := 10+4*ε
def z : R := 10-4*ε

theorem lifted (x : R) :
    x^3-x-1 = (x-3)*(x-y)*(x-z) := product ε mod23 square x

theorem oriented : (3-y)*(3-z)*(y-z)=ε := orient ε mod23 square

theorem separated : (3:R)≠y ∧ (3:R)≠z ∧ y≠z := by
  have h : (3-y)*(3-z)*(y-z) ≠ 0 := oriented.trans_ne survives
  refine ⟨fun a => h ?_,fun a => h ?_,fun a => h ?_⟩ <;> rw [a] <;> simp

theorem exchanged : bar y=z ∧ bar z=y := by
  simp only [y,z,map_add,map_ofNat,map_sub,map_mul,RamifiedRing31.flip]
  constructor <;> ring

theorem collapsed : y^23=10 ∧ z^23=10 := by
  let F := frobenius R 23
  have h : F ε=0 := by
    change ε^23=0
    rw [show 23=2+21 by decide,pow_add,square,zero_mul]
  change F y=10 ∧ F z=10
  simp only [y,z,map_add,map_ofNat,map_sub,map_mul,h,mul_zero,add_zero,sub_zero,and_self]

theorem chosen (a b : R) (hs : 3+a+b=0) (hp : 3*a+3*b+a*b= -1)
    (ho : (3-a)*(3-b)*(a-b)=ε) : a=y ∧ b=z := unique ε mod23 a b hs hp ho

#print axioms product
#print axioms orient
#print axioms all_lifts
#print axioms unique
#print axioms first_order
#print axioms lifted
#print axioms oriented
#print axioms separated
#print axioms exchanged
#print axioms collapsed
#print axioms chosen
end PrimeOrb.Lift31
end
