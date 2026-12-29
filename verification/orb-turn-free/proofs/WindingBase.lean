import DedekindDiscriminant23Hilbert
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldPrimeSplitting
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.MathlibFrobeniusHilbertComparison
import WindingSign
import WindingIdeals

noncomputable section
open scoped NumberField nonZeroDivisors
open FieldTarget NumberField IsDedekindDomain ClassFieldTheory
open GlobalClassFieldTheory GlobalClassFieldTheory.GlobalClassFields
open GlobalClassFieldTheory.Reciprocity
namespace OrbWinding
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
local notation "L" => Discriminant23GaloisField
local notation "F" => (discriminant23QuadraticSubfield : Type)
local notation "ω" => discriminant23Omega
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "G" => (L ≃ₐ[F] L)
local instance cyc : IsCyclic G := discriminant23_relative_galois_cyclic
local instance ab : IsAbelianGalois F L := IsAbelianGalois.of_isCyclic F L

open private cubic_pair cubic_root_isIntegral from DedekindDiscriminant23Unramified
theorem integralRoots : ∃ x y z : 𝓞 L, PF.Triple x y z ∧
    orient x y z = algebraMap (𝓞 F) (𝓞 L) ω := by
  have hcard : Nat.card G = 3 := by
    rw [IsGalois.card_aut_eq_finrank, discriminant23_relative_finrank]
  let : Finite G := IsGaloisGroup.finite G F L
  let : Fintype G := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcard
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σ,hne⟩ := exists_ne (1:G)
  have hex : ∃ a ∈ discriminant23Cubic.rootSet L, σ a ≠ a := by
    by_contra! h
    apply hne
    apply AlgEquiv.restrictScalars_injective ℚ
    change (σ.restrictScalars ℚ : discriminant23Cubic.Gal) = 1
    exact Polynomial.Gal.ext discriminant23Cubic h
  obtain ⟨a, ha, hmove⟩ := hex
  let b : L := σ a
  have hfa : a ^ 3 - a - 1 = 0 := by
    simpa [discriminant23Cubic] using Polynomial.aeval_eq_zero_of_mem_rootSet ha
  have hfb : b ^ 3 - b - 1 = 0 := by
    simpa only [b, map_sub, map_pow, map_one, map_zero] using congrArg σ hfa
  let x : 𝓞 L := ⟨a, cubic_root_isIntegral hfa⟩
  let y : 𝓞 L := ⟨b, cubic_root_isIntegral hfb⟩
  let z := -x-y
  have q : x^2+x*y+y^2=1 := by
    apply RingOfIntegers.coe_injective
    exact cubic_pair hfa hfb (Ne.symm hmove)
  have r : x^3-x-1=0 := by
    apply RingOfIntegers.coe_injective
    exact hfa
  have h : PF.Triple x y z :=
    ⟨by dsimp [z]; ring, by dsimp [z]; linear_combination -q,
      by dsimp [z]; linear_combination r - x*q⟩
  let w := algebraMap (𝓞 F) (𝓞 L) ω
  have hw : w^2 = w-6 := by
    simpa only [w,map_pow,map_sub,map_ofNat] using congrArg (algebraMap (𝓞 F) (𝓞 L)) discriminant23Omega_sq
  have ho : orient x y z ^ 2 - orient x y z + 6 = 0 := by
    apply RingOfIntegers.coe_injective
    have h' := reduceRoots (algebraMap (𝓞 L) L) h
    have l := OrbCarry.disc h'
    rw [← ordered h'] at l
    change algebraMap (𝓞 L) L (orient x y z ^ 2 - orient x y z + 6) = 0
    rw [map_add,map_sub,map_pow,map_ofNat,reduceOrient]
    linear_combination l / 4
  have h0 : (orient x y z - w)*(orient x y z+w-1)=0 := by linear_combination ho - hw
  rcases mul_eq_zero.mp h0 with h1|h1
  · exact ⟨x,y,z,h,sub_eq_zero.mp h1⟩
  · have hr : PF.Triple x z y := ⟨by linear_combination h.sum,
      by linear_combination h.pairs, by linear_combination h.prod⟩
    refine ⟨x,z,y,hr,?_⟩
    change orient x z y = w
    rw [simple hr]
    rw [simple h] at h1
    linear_combination -h1 - (3*x^2-1)*h.sum + 3*r

open private prime_product_of_membership from DedekindDiscriminant23ClassNumber
local notation "I₂" => discriminant23NormTwoIdeal
theorem primePair (a b : ℤ) {p : ℕ} [Fact p.Prime] (ho : Odd p)
    (hp : (p:ℤ) = 2*a^2+a*b+3*b^2) :
    ∃ J : Ideal (𝓞 F), J.absNorm = p ∧ (p:𝓞 F) ∈ J ∧
      2*(a:𝓞 F)+ω*b ∈ J ∧ I₂ * J = Ideal.span {2*(a:𝓞 F)+ω*b} := by
  have hb := normWitness ho a b hp
  let r := -2*(a:ZMod p)/b
  have h0 : (0:ZMod p) = 2*(a:ZMod p)^2+a*b+3*b^2 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hp
  have hr : r^2-r+6=0 := by
    dsimp [r]
    field_simp
    linear_combination -2*h0
  let J := discriminant23ResidueIdeal p r hr
  have nJ : J.absNorm = p := discriminant23ResidueIdeal_absNorm r hr
  have hin : 2*(a:𝓞 F)+ω*b ∈ J := by
    change discriminant23ResidueHom r hr _ = 0
    have ew : discriminant23ResidueHom r hr ω = r := by
      simpa using discriminant23ResidueHom_apply hr 0 1
    rw [map_add,map_mul,map_mul,map_ofNat,map_intCast,map_intCast,ew]
    dsimp [r]
    field_simp
    ring
  refine ⟨J,nJ,?_,hin,?_⟩
  · change discriminant23ResidueHom r hr (p:𝓞 F) = 0
    simp
  have ni := discriminant23NormTwoIdeal_absNorm
  apply prime_product_of_membership (by rw [ni]; decide) (by rw [nJ]; exact Fact.out)
  · intro he
    rw [he,nJ] at ni
    obtain ⟨c,hc⟩ := ho
    omega
  · have hi := (discriminant23NormTwoIdeal_mem (2*a) b).mpr (dvd_mul_right 2 a)
    push_cast at hi
    rwa [mul_comm ω]
  · exact hin
  · rw [ni,nJ,mul_comm ω]
    have hn := discriminant23_quadratic_norm (2*a) b
    push_cast at hn
    rw [hn, show (2*a)^2+2*a*b+6*b^2 = 2*(p:ℤ) by linear_combination -2*hp]
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    rfl

attribute [local instance] hilbertPrimeSplittingClassGroupIsMulCommutative
local instance infUnr : IsUnramifiedAtInfinitePlaces F L :=
  discriminant23_relative_everywhereUnramified.2

def art (v : V) : G := arithmeticFinitePlacePrimeArtin (K := F) («L» := L) v

theorem reciprocity (v t : V) (x : 𝓞 F)
    (h : v.asIdeal * t.asIdeal = Ideal.span {x}) : art v * art t = 1 := by
  have hu : ramifiedBaseFinitePlaces (K := F) («L» := L) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hm
    obtain ⟨P,_,hr⟩ := (mem_ramifiedBaseFinitePlaces_iff (K := F) («L» := L) u).mp hm
    exact hr (discriminant23_relative_unramified P)
  have hd : Module.finrank F L = classNumber F := by
    rw [discriminant23_relative_finrank,discriminant23_class_number]
  let A : (Ideal (𝓞 F))⁰ := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  let B : (Ideal (𝓞 F))⁰ := ⟨t.asIdeal, mem_nonZeroDivisors_of_ne_zero t.ne_bot⟩
  have hx : x ≠ 0 := by
    intro hz
    apply mul_ne_zero (nonZeroDivisors.coe_ne_zero A) (nonZeroDivisors.coe_ne_zero B)
    simpa [hz] using h
  have hc : ClassGroup.mk F (FractionalIdealGroup.prime v) =
      (ClassGroup.mk F (FractionalIdealGroup.prime t))⁻¹ := by
    have ea : FractionalIdealGroup.prime v = FractionalIdeal.mk0 F A := Units.ext rfl
    have eb : FractionalIdealGroup.prime t = FractionalIdeal.mk0 F B := Units.ext rfl
    rw [ea,eb,ClassGroup.mk_mk0,ClassGroup.mk_mk0]
    exact ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨x,hx,h⟩
  let m := QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
  let q := QuotientGroup.mk' (ideleClassNorm F L).range
  have hq : q (m (IdeleGroup.finitePrimeIdele v) * m (IdeleGroup.finitePrimeIdele t)) = 1 := by
    rw [map_mul]
    have e := maximalEverywhereUnramifiedCyclicFrobeniusClass_eq_finitePrimeIdeleClass hu hd
    dsimp only [m,q]
    rw [← e v, ← e t]
    unfold maximalEverywhereUnramifiedCyclicFrobeniusClass
    rw [hc,map_inv,inv_mul_cancel]
  have hz := (globalIdeleClassArtinMonoidHom_eq_one_iff (K := F) («L» := L) _).mpr
    ((QuotientGroup.eq_one_iff _).mp hq)
  rw [map_mul] at hz
  dsimp only [m] at hz
  rw [globalIdeleClassArtinMonoidHom_mk,globalIdeleClassArtinMonoidHom_mk] at hz
  unfold art arithmeticFinitePlacePrimeArtin
  rw [arithmeticGlobalArtinMonoidHom_apply,arithmeticGlobalArtinMonoidHom_apply,
    eq_inv_of_mul_eq_one_right hz,inv_inv,inv_mul_cancel]

theorem reduction (v : V) {p : ℕ} (hp : p.Prime) (hn : v.asIdeal.absNorm = p)
    (hpv : (p:𝓞 F) ∈ v.asIdeal) :
    ∃ (k : Type) (_ : Field k) (_ : CharP k p) (i : 𝓞 L →+* k),
      (∀ t ∈ v.asIdeal, i (algebraMap (𝓞 F) (𝓞 L) t) = 0) ∧
      ∀ x : 𝓞 L, i (art v • x) = i x ^ p := by
  obtain ⟨Q,hQ,ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  let : Q.IsMaximal := hQ
  let : Q.LiesOver v.asIdeal := ho
  let P : HeightOneSpectrum (𝓞 L) :=
    ⟨Q,hQ.isPrime,Ideal.ne_bot_of_mem_primesOver v.ne_bot ⟨hQ.isPrime,ho⟩⟩
  let k := (𝓞 L) ⧸ Q
  let : Field k := Ideal.Quotient.field Q
  let i : 𝓞 L →+* k := Ideal.Quotient.mk Q
  have kill : ∀ t ∈ v.asIdeal, i (algebraMap (𝓞 F) (𝓞 L) t) = 0 :=
    fun t ht => (Ideal.Quotient.eq_zero_iff_mem).mpr ((Ideal.mem_of_liesOver Q v.asIdeal t).mp ht)
  have hz := kill _ hpv
  rw [map_natCast,map_natCast] at hz
  refine ⟨k,inferInstance,(CharP.charP_iff_prime_eq_zero hp).mpr hz,i,kill,?_⟩
  have he : art v = arithmeticFrobeniusAt (K := F) P :=
    GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt v P ho
      (discriminant23_relative_unramified P)
  let : Finite G := IsGaloisGroup.finite G F L
  let : IsGaloisGroup G (𝓞 F) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing G (𝓞 F) (𝓞 L) F L
  have ha : IsArithFrobAt (𝓞 F) (art v) Q := by
    rw [he]
    exact IsArithFrobAt.arithFrobAt (𝓞 F) G Q
  intro x
  have e := ha.mk_apply x
  rw [← ho.over, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hn] at e
  exact e

theorem signed (p : ℕ) (hp : p.Prime) (ho : Odd p) (a b : ℤ)
    (hb : (p:ℤ) = 2*a^2+a*b+3*b^2) :
    (OrbCarry.delta p : ZMod p)*b = 4*a+b := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,z,h,hw⟩ := integralRoots
  obtain ⟨J,nJ,pJ,hJ,hprod⟩ := primePair a b ho hb
  let v : V := ⟨I₂,discriminant23NormTwoIdeal_isPrime,by
    intro e
    have n := discriminant23NormTwoIdeal_absNorm
    rw [e,Ideal.absNorm_bot] at n
    contradiction⟩
  have hprime : J.absNorm.Prime := by rwa [nJ]
  let t : V := ⟨J,Ideal.isPrime_of_irreducible_absNorm
    ((Nat.irreducible_iff_prime).mpr (Nat.prime_iff.mp hprime)),by
      intro e
      rw [e,Ideal.absNorm_bot] at nJ
      exact hp.ne_zero nJ.symm⟩
  have i2 : ((2:ℕ):𝓞 F) ∈ v.asIdeal := by
    simpa using (discriminant23NormTwoIdeal_mem 2 0).mpr (dvd_refl 2)
  have iw : ω ∈ v.asIdeal := by
    simpa using (discriminant23NormTwoIdeal_mem 0 1).mpr (dvd_zero 2)
  obtain ⟨k,fk,ck,i,hi,fi⟩ := reduction v Nat.prime_two discriminant23NormTwoIdeal_absNorm i2
  obtain ⟨l,fl,cl,j,hj,fj⟩ := reduction t hp nJ pJ
  let σ : 𝓞 L →+* 𝓞 L := (RingOfIntegers.mapAlgEquiv (art v)).toRingEquiv.toRingHom
  have e := reciprocity t v (2*(a:𝓞 F)+ω*b) (by rw [mul_comm]; exact hprod)
  apply congruence (p := p) i j σ a b h
  · rw [hw]; exact hi _ iw
  · have hkill := hj _ hJ
    rw [map_add,map_mul,map_mul,map_ofNat,map_intCast,map_intCast] at hkill
    rw [hw]
    exact hkill
  · exact fi
  · intro r
    change j (art v • r) ^ p = j r
    rw [← fj, ← mul_smul, e, one_smul]

/-- Includes the even prime. -/
theorem all_primes (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (hb : (p:ℤ) = 2*a^2+a*b+3*b^2) :
    (OrbCarry.delta p : ZMod p)*b = 4*a+b := by
  rcases hp.eq_two_or_odd' with rfl | ho
  · norm_num at hb
    have hh : b^2 < 1 := by nlinarith [sq_nonneg (4*a+b)]
    have hz : b = 0 := by
      by_contra h
      have : 0 < b^2 := sq_pos_of_ne_zero h
      omega
    rw [hz,show (4 : ZMod 2) = 0 by
      have h2 := ZMod.natCast_self 2
      rw [Nat.cast_ofNat] at h2
      linear_combination 2*h2]
    simp
  · exact signed p hp ho a b hb

theorem modEq (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (hb : (p:ℤ) = 2*a^2+a*b+3*b^2) :
    OrbCarry.delta p * b ≡ 4*a+b [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact all_primes p hp a b hb

#print axioms integralRoots
#print axioms primePair
#print axioms reciprocity
#print axioms reduction
#print axioms signed
#print axioms all_primes
#print axioms modEq
end OrbWinding
