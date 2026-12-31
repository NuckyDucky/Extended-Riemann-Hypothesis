import Discriminant23RamifiedPrime
import DedekindDiscriminant23NormForms
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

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

/- Residues529/Residues529.lean -/
section
attribute [local instance 3000] ZMod.decidableEq
namespace PrimeOrb.Residues529
open TrivSqZeroExt
abbrev F := ZMod 23
abbrev D := DualNumber F

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem mod_cubic : ∀ x : ZMod 529, x^3-x-1=0 ↔ x=348 := by decide

theorem base_no_sixth : ∀ a : F, a^2-a+1≠0 := by decide

theorem mod_no_sixth (x : ZMod 529) : x^2-x+1 ≠ 0 := by
  let π := ZMod.castHom (show 23 ∣ 529 by decide) (ZMod 23)
  intro h
  apply base_no_sixth (π x)
  simpa only [map_add,map_sub,map_pow,map_one,map_zero] using congrArg π h

theorem dual_no_sixth (x : D) : x^2-x+1 ≠ 0 := by
  intro h
  apply base_no_sixth (fst x)
  simpa only [pow_two,fst_add,fst_sub,fst_mul,fst_one,fst_zero] using congrArg fst h

lemma coordinates (x : D) :
    x^3-x-1=0 ↔ fst x^3-fst x-1=0 ∧ (3*fst x^2-1)*snd x=0 := by
  have he : ∀ y : D, y=0 ↔ fst y=0 ∧ snd y=0 := by
    intro y
    exact ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,fun h => TrivSqZeroExt.ext h.1 h.2⟩
  rw [he]
  simp only [pow_succ,pow_zero,one_mul,fst_sub,snd_sub,DualNumber.snd_mul,fst_mul,fst_one,snd_one]
  ring_nf

theorem dual_cubic (x : D) :
    x^3-x-1=0 ↔ (fst x=3 ∧ snd x=0) ∨ fst x=10 := by
  have er : ∀ a : F, a^3-a-1=0 ↔ a=3 ∨ a=10 := by decide
  have e3 : ∀ b : F, (3*(3:F)^2-1)*b=0 ↔ b=0 := by decide
  have e10 : 3*(10:F)^2-1=0 := by decide
  rw [coordinates,er]
  by_cases ha : fst x=3
  · rw [ha,e3]
    simp [show (3:F) ≠ 10 by decide]
  by_cases hb : fst x=10
  · simp [hb,e10]
  simp [ha,hb]

theorem dual_card : Nat.card D=529 := by
  change Nat.card (F × F)=529
  rw [Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card]

def point (a b : F) : D := (a,b)
def roots := {x : D // x^3-x-1=0}

def encode : Option F → roots
  | none => ⟨point 3 0,(dual_cubic _).mpr (Or.inl ⟨rfl,rfl⟩)⟩
  | some b => ⟨point 10 b,(dual_cubic _).mpr (Or.inr rfl)⟩

def decode (x : roots) : Option F :=
  if fst x.val = 3 then none else some (snd x.val)

theorem dual_count : Nat.card {x : D // x^3-x-1=0}=24 := by
  have e : Option F ≃ roots := {
    toFun := encode
    invFun := decode
    left_inv := by
      intro b
      cases b with
      | none => simp [decode,encode,point]
      | some b => simp [decode,encode,point,show (10:F) ≠ 3 by decide]
    right_inv := by
      intro x
      apply Subtype.ext
      rcases (dual_cubic x.val).mp x.property with ⟨ha,hb⟩|ha
      · rw [decode,ite_eq_left ha]
        exact TrivSqZeroExt.ext ha.symm hb.symm
      · have hn : fst x.val≠3 := by rw [ha]; decide
        rw [decode,ite_eq_right hn]
        exact TrivSqZeroExt.ext ha.symm rfl }
  change Nat.card roots=24
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,ZMod.card]

#print axioms mod_cubic
#print axioms mod_no_sixth
#print axioms dual_no_sixth
#print axioms coordinates
#print axioms dual_cubic
#print axioms dual_card
#print axioms dual_count

end PrimeOrb.Residues529
end

/- Compare31/Ring529.lean.in -/
noncomputable section
namespace PrimeOrb.Ring529
open PrimeOrb.RamifiedRing31 FieldTarget NumberField
open scoped NumberField
open TrivSqZeroExt
open PrimeOrb.Residues529
local notation "O" => 𝓞 (discriminant23QuadraticSubfield : Type)
local notation "E" => (DualNumber.eps : D)
set_option maxHeartbeats 1700000
set_option maxRecDepth 6800

theorem card : Nat.card R=529 := by
  have h : I=discriminant23RamifiedPrime.asIdeal^2 := by
    rw [discriminant23_ramifiedPrime_asIdeal,Ideal.span_singleton_pow,
        discriminant23_ramifiedGenerator_sq,Ideal.span_singleton_neg]
    rfl
  change Nat.card (O ⧸ I)=529
  rw [← Ideal.absNorm_eq_natCard,h,map_pow,discriminant23_ramifiedPrime_absNorm]
  norm_num

theorem charD : (23:D)=0 := by
  change ((23:ℕ):D)=0
  apply TrivSqZeroExt.ext
  · rw [fst_natCast,fst_zero];exact CharP.cast_eq_zero (ZMod 23) 23
  · rw [snd_natCast,snd_zero]

def r : D := 12*(1+E)
theorem hr : r^2-r+6 = 0 := by
  unfold r
  have e : E^2=0 := DualNumber.eps_pow_two
  linear_combination 144*e+(6+12*E)*charD

def reduce : O →+* D := discriminant23ResidueHom r hr

theorem omega_image : reduce discriminant23Omega = r := by
  simpa [reduce] using (discriminant23ResidueHom_apply (r:=r) hr 0 1)

def toDual : R →+* D := Ideal.Quotient.lift I reduce (by
  intro x hx
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hx
  rw [hy,map_mul,map_ofNat,charD,zero_mul])

theorem epsilon : toDual ε=E := by
  change reduce discriminant23RamifiedGenerator=E
  rw [discriminant23RamifiedGenerator,map_sub,map_mul,map_ofNat,map_one,omega_image,r]
  linear_combination (1+E)*charD

theorem onto : Function.Surjective toDual := by
  intro z
  refine ⟨(z.fst.val:R)+z.snd.val*ε,?_⟩
  rw [map_add,map_mul,map_natCast,map_natCast,epsilon]
  apply TrivSqZeroExt.ext <;>
    simp only [fst_add,snd_add,fst_mul,DualNumber.snd_mul,fst_natCast,snd_natCast,
      DualNumber.fst_eps,DualNumber.snd_eps,ZMod.natCast_zmod_val,mul_zero,
      mul_one,zero_add,add_zero]

def equiv : R ≃+* D :=
  let _ : Finite R := Nat.finite_of_card_ne_zero (card.trans_ne (by decide))
  RingEquiv.ofBijective toDual ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨onto,card.trans dual_card.symm⟩)

theorem equiv_generator : equiv ε=E := epsilon

theorem no_sixth (x : R) : x^2-x+1 ≠ 0 := by
  intro h
  apply dual_no_sixth (equiv x)
  simpa only [map_add,map_sub,map_pow,map_one,map_zero] using congrArg equiv h

theorem cubic : Nat.card {x : R // x^3-x-1=0}=24 := by
  have e : {x : R // x^3-x-1=0} ≃ {x : D // x^3-x-1=0} :=
    Equiv.subtypeEquiv equiv.toEquiv fun x => by
      change x^3-x-1=0 ↔ (equiv x)^3-equiv x-1=0
      rw [← equiv.injective.eq_iff (a:=x^3-x-1) (b:=0)]
      simp only [map_sub,map_pow,map_one,map_zero]
  rw [Nat.card_congr e,dual_count]
#print axioms card
#print axioms hr
#print axioms epsilon
#print axioms onto
#print axioms equiv_generator
#print axioms no_sixth
#print axioms cubic
end PrimeOrb.Ring529
end
