import TurnFront
import TurnCriterion
import WindingIdeals
import DedekindDiscriminant23Hilbert
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldPrimeSplitting
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.MathlibFrobeniusHilbertComparison
import EllipseReduction
import Discriminant23CubicRootTrace
import Mathlib.Analysis.Analytic.IsolatedZeros
import DedekindDiscriminant23DottieReading
import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta
import AxisMean
import OrbitAny
import OrbitRescale
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import FieldTarget
import Mathlib.NumberTheory.Harmonic.Bounds
/- Source selections from the packaged verification/orb-turn-free/proofs.
The Perrin version here uses TurnScaleBounds and avoids the old OrbStrip imports. -/

/- The field calculation reuses the original ordered23 PF triple, the permutation
argument of Cycle and the discriminant calculation of TurnContent. -/
noncomputable section
namespace OrbCarry
open PF Plane23.Patch23
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500

def back : ℕ → ℤ
  | 0 => 3
  | 1 => -1
  | 2 => 1
  | n+3 => back n - back (n+2)
def delta (n : ℕ) : ℤ := (per (n-1) : ℤ) - back (n-1)
def residue (p : ℕ) : ℕ := (-(delta p : ZMod p)^2).val

variable {K : Type} [Field K] {x y z : K}
lemma back_trace (h : Triple x y z) (n : ℕ) :
    (back n : K) = (x*y)^n+(x*z)^n+(y*z)^n := by
  have step (u v : K) (hh : u^3=u+1) (g : u*v=1) : v^3=1-v^2 := by
    have t : (u*v)^3 = (u+1)*v^3 := by rw [mul_pow,hh]
    rw [g,one_pow,add_mul,one_mul,show u*v^3=u*v*v^2 by ring,g] at t
    linear_combination -t
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [back]
    | 1 => simpa [back] using h.pairs.symm
    | 2 =>
      rw [back,Int.cast_one]
      linear_combination -(x*y+x*z+y*z-1)*h.pairs + 2*x*y*z*h.sum
    | n+3 =>
      rw [back,Int.cast_sub,ih n (by omega),ih (n+2) (by omega)]
      obtain ⟨a,b,c⟩ := h.roots
      rw [pow_add (x*y) n 3,pow_add (x*z) n 3,pow_add (y*z) n 3,
        step z _ c (by linear_combination h.prod),
        step y _ b (by linear_combination h.prod),
        step x _ a (by linear_combination h.prod)]
      simp only [pow_add]
      ring

lemma difference (h : Triple x y z) (n : ℕ) (hn : 0 < n) :
    (delta n : K) = (x^n-x)*(y^n-y)*(z^n-z) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e : x^k*y^k*z^k=1 := by rw [←mul_pow,←mul_pow,h.prod,one_pow]
  rw [delta,Nat.succ_sub_one,Int.cast_sub,Int.cast_natCast,powers h,back_trace h]
  simp only [mul_pow,pow_succ]
  linear_combination -e - ((x^k-1)*(y^k-1)*(z^k-1))*h.prod

lemma disc (h : Triple x y z) :
    ((x-y)*(y-z)*(z-x))^2 = -23 := by
  have m : (x-y)*(x-z) = 3*x^2-1 := by linear_combination h.pairs - 2*x*h.sum
  have t : (y-z)^2 = 4-3*x^2 := by
    linear_combination (3*x+y+z)*h.sum - 4*h.pairs
  rw [show (x-y)*(y-z)*(z-x) = -((x-y)*(x-z))*(y-z) by ring,
    mul_pow,neg_sq,m,t]
  linear_combination -27*(x^3-x+1)*h.roots.1

lemma rotated (h : Triple x y z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (n : ℕ) (hn : 0 < n) (f : K →+* K) (hf : ∀ t, f t = t^n)
    (hs : x^n ≠ x ∧ y^n ≠ y ∧ z^n ≠ z) : -(delta n : K)^2 = 23 := by
  rw [difference h n hn]
  have moves (u : K) (hu : u^3=u+1) : u^n=x ∨ u^n=y ∨ u^n=z := by
    have e := congrArg f hu
    rw [map_pow,map_add,map_one,hf] at e
    have eq := h.factor (u^n)
    rw [e,add_sub_cancel_left,sub_self] at eq
    simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using eq
  have inj (a b : K) (ne : a ≠ b) : a^n ≠ b^n := by
    rw [← hf,← hf]
    exact f.injective.ne ne
  have d := inj x y xy
  have e := inj x z xz
  have g := inj y z yz
  obtain ⟨hx,hy,hz⟩ := h.roots
  rcases moves x hx with a|a|a <;> rcases moves y hy with b|b|b <;>
    rcases moves z hz with c|c|c <;> try solve | exfalso; grind only
  all_goals rw [a,b,c]; linear_combination -disc h

open scoped Classical in
theorem constant (p : ℕ) (hp : p.Prime) (hn : 23 < p) :
    residue p = if Missing p then 23 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let L := AlgebraicClosure (ZMod p)
  let m := ZMod.castHom (dvd_refl p) L
  have h23 : (23 : L) ≠ 0 := by
    rw [← map_ofNat m]
    exact fun e => ZMod.prime_ne_zero p 23 hn.ne' (m.injective (e.trans (map_zero m).symm))
  obtain ⟨x,y,z,h,xy,xz,yz⟩ := distinctTriple h23
  unfold residue
  split
  next hm =>
    have e : -(delta p : ZMod p)^2 = 23 := by
      apply m.injective
      rw [map_neg,map_pow,map_intCast,map_ofNat]
      exact rotated h xy xz yz p hp.pos (frobenius L p) (fun _ => rfl) ((fixed_test h).mp hm)
    rw [e,show (23:ZMod p) = ((23:ℕ) : ZMod p) by norm_num,
      ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  next hm =>
    have e : (delta p : ZMod p) = 0 := by
      apply m.injective
      rw [map_intCast,map_zero,difference h p hp.pos]
      rw [fixed_test h] at hm
      simp only [mul_eq_zero,sub_eq_zero,or_assoc]
      tauto
    simp [e]

open AggregateReceiver FieldTarget PrimeOrb Filter NumberField
open SuperZetaResearch.Discriminant23SplitMass
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private cubic cubic_monic from Discriminant23FactorialSplitMask

lemma missing_iff (p : ℕ) (hp : p.Prime) :
    Missing p ↔ discriminant23CubicRootCount p = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [discriminant23CubicRootCount, dite_eq_left hp]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [Missing, Multiset.mem_toFinset, Polynomial.mem_roots (cubic_monic _).ne_zero,
    Polynomial.IsRoot]
  simp [cubic]

local notation "W" => Discriminant23GaloisField
local notation "Q23" => (discriminant23QuadraticSubfield : Type)

def scalar (p : Nat.Primes) : ℝ := (residue p.val : ℝ) / 46 * dLog p

theorem prime (p : Nat.Primes) (hp : 23 < p.val) :
    derivedAverage W p = scalar p := by
  classical
  have a0 : ClassRows.turn 0 = 0 := rfl
  have a1 : ClassRows.turn 1 = 0 := rfl
  have a2 : ClassRows.turn 2 = 1/2 := rfl
  have h := discriminant23CubicRootCount_eq_split_indicators p.property hp.ne'
  rw [Sextic.average p hp.ne',scalar,constant _ p.property hp]
  have test : Missing p.val ↔ (discriminant23CubicRootCount p.val : ℤ) = 0 := by
    rw [missing_iff _ p.property]
    simp
  rw [if_congr test rfl rfl,h]
  unfold Sextic.tag23
  by_cases hk : rationalPrimeSplitsCompletely W p.val <;>
    by_cases hf : rationalPrimeSplitsCompletely Q23 p.val <;>
      norm_num [hk,hf,a0,a1,a2]

theorem band {q : ℕ} {P : ScaleParams} {s : Scale q P} (hb : 23 < s.m)
    {u : ℝ} (hu : u ∈ s.H.carrier) :
    s.core.weight (u/s.X) (derivedAverage W) = s.core.weight (u/s.X) scalar := by
  rw [Band.weight,Band.weight]
  exact Finset.sum_congr rfl fun p hp => prime p (hb.trans_le (Pullback.escape hu hp))

end OrbCarry
end

/-!
The inverse Frobenius input uses two residue homomorphisms out of the
same domain of integral roots. No cycle or sign is chosen in this input.
-/
namespace OrbWinding
open OrbCarry PF

variable {R : Type} [CommRing R] {x y z : R}

def orient (x y z : R) : R := -1 - (x^2*y + y^2*z + z^2*x)

theorem cyclic (x y z : R) : orient y z x = orient x y z := by
  unfold orient
  ring

theorem ordered (h : Triple x y z) :
    2 * orient x y z - 1 = (x-y)*(y-z)*(z-x) := by
  unfold orient
  linear_combination -(x*y+x*z+y*z)*h.sum + 3*h.prod

theorem simple (h : Triple x y z) :
    orient x y z = -1-x-(3*x^2-1)*y := by
  have t : y*z=x^2-1 := by linear_combination h.pairs - x*h.sum
  have s : z^2=1+x*y := by linear_combination z*h.sum - h.pairs
  unfold orient
  linear_combination -y*t - x*s

theorem rotateRoots (h : Triple x y z) : Triple y z x := by
  exact ⟨by linear_combination h.sum, by linear_combination h.pairs,
    by linear_combination h.prod⟩

theorem reduceRoots {F : Type} [Field F] (f : R →+* F) (h : Triple x y z) :
    Triple (f x) (f y) (f z) := by
  exact ⟨by simpa using congrArg f h.sum, by simpa using congrArg f h.pairs,
    by simpa using congrArg f h.prod⟩

theorem reduceOrient {F : Type} [Field F] (f : R →+* F) :
    f (orient x y z) = orient (f x) (f y) (f z) := by simp [orient]

section Two
variable {F : Type} [Field F] [CharP F 2]

theorem atTwo {a b c : F} (h : Triple a b c) (hw : orient a b c = 0) :
    a^2 ≠ a ∧ a^2 ≠ b := by
  have ha := h.roots.1
  constructor
  · intro e
    apply one_ne_zero (α := F)
    rw [pow_succ, e, ← pow_two, e] at ha
    linear_combination -ha
  · intro e
    apply one_ne_zero (α := F)
    rw [simple h, ← e] at hw
    have htwo : (2 : F) = 0 := by simpa using (CharP.cast_eq_zero F 2)
    linear_combination -hw - 3*a*ha - (2*a+a^2)*htwo

variable [IsDomain R] (i : R →+* F) (σ : R →+* R)

theorem calibrated (h : Triple x y z) (hw : i (orient x y z) = 0)
    (fr : ∀ t, i (σ t) = i t ^ 2) : σ x = z := by
  have hroot := congrArg σ h.roots.1
  rw [map_pow,map_add,map_one] at hroot
  have t := h.factor (σ x)
  rw [hroot] at t
  have zero : (σ x-x)*(σ x-y)*(σ x-z) = 0 := by linear_combination t
  simp only [mul_eq_zero,sub_eq_zero] at zero
  rw [reduceOrient] at hw
  obtain ⟨hn,hr⟩ := atTwo (reduceRoots i h) hw
  rcases zero with (e|e)|e
  · exact (hn ((fr x).symm.trans (congrArg i e))).elim
  · exact (hr ((fr x).symm.trans (congrArg i e))).elim
  · exact e

end Two

variable {F L : Type} [Field F] [CharP F 2] [Field L]
variable [IsDomain R] {p : ℕ} (i : R →+* F) (j : R →+* L) (σ : R →+* R)

/-- Only the inverse action modulo the second prime is required. -/
theorem residue_direction (hp : 0 < p) (h : Triple x y z)
    (hw : i (orient x y z) = 0) (fr : ∀ t, i (σ t) = i t ^ 2)
    (inv : ∀ t, j (σ t) ^ p = j t) :
    (delta p : L) = 1 - 2 * j (orient x y z) := by
  have ex := calibrated i σ h hw fr
  have ey := calibrated i σ (rotateRoots h) (by rw [cyclic]; exact hw) fr
  have ez := calibrated i σ (rotateRoots (rotateRoots h)) (by rw [cyclic,cyclic]; exact hw) fr
  have hx := inv y
  have hy := inv z
  have hz := inv x
  rw [ey] at hx
  rw [ez] at hy
  rw [ex] at hz
  have hj := reduceRoots j h
  rw [difference hj p hp,hx,hy,hz,reduceOrient]
  linear_combination ordered hj

/-- If (2a + wb) is the product of I and the selected prime,
    the two arithmetic Frobenius actions are inverse. -/
theorem congruence [CharP L p] [Fact p.Prime] (a b : ℤ)
    (h : Triple x y z) (hw : i (orient x y z) = 0)
    (hv : j (2*(a:R) + orient x y z * (b:R)) = 0)
    (fr : ∀ t, i (σ t) = i t ^ 2) (inv : ∀ t, j (σ t) ^ p = j t) :
    (delta p : ZMod p) * b = 4 * a + b := by
  let f := ZMod.castHom (dvd_refl p) L
  apply f.injective
  simp only [map_mul, map_intCast, map_add, map_ofNat]
  rw [residue_direction i j σ (Fact.out : p.Prime).pos h hw fr inv]
  rw [map_add, map_mul, map_ofNat, map_intCast, map_mul, map_intCast] at hv
  linear_combination -2*hv

#print axioms atTwo
#print axioms calibrated
#print axioms residue_direction
#print axioms congruence

end OrbWinding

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

end OrbWinding
end

/-!
# The two integral tests for a turn at discriminant −23

The descent is FieldTarget.CylinderThesis.Ellipse.isotropic_rep.
The principal case uses the integral roots, reciprocity and reduction
from WindingBase. The converse uses its signed Artin congruence and the
calculation of the square in WindingMin.split. The change of variables
is the one in hex29-torus/Torus29.lean (substB and windB).
-/
noncomputable section
open scoped NumberField
open FieldTarget NumberField IsDedekindDomain
open OrbCarry Plane23.Patch23
namespace OrbWinding.Price

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
local notation "L" => Discriminant23GaloisField
local notation "F" => (discriminant23QuadraticSubfield : Type)
local notation "ω" => discriminant23Omega
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "G" => (L ≃ₐ[F] L)

/-- A principal prime has trivial Artin element. Applying reciprocity to
its square suffices since the relative Galois group has order three. -/
theorem principal_art (v : V) (z : 𝓞 F) (h : v.asIdeal = Ideal.span {z}) :
    art v = 1 := by
  have h₂ := reciprocity v v (z*z) (by rw [h, Ideal.span_singleton_mul_span_singleton])
  have h₃ : art v ^ Nat.card G = 1 := pow_card_eq_one'
  have card : Nat.card G = 3 := by
    rw [IsGalois.card_aut_eq_finrank, discriminant23_relative_finrank]
  rw [card, show 3 = 2+1 from rfl, pow_succ, pow_two, h₂, one_mul] at h₃
  exact h₃

theorem principal_root (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (ha : (p:ℤ) = a^2+a*b+6*b^2) : ¬ Missing p := by
  let : Fact p.Prime := ⟨hp⟩
  let z : 𝓞 F := (a : 𝓞 F) + b * ω
  let J : Ideal (𝓞 F) := Ideal.span {z}
  have nJ : J.absNorm = p := by
    rw [Ideal.absNorm_span_singleton, discriminant23_quadratic_norm, ← ha, Int.natAbs_natCast]
  have hprime : J.absNorm.Prime := by rwa [nJ]
  let v : V := ⟨J,Ideal.isPrime_of_irreducible_absNorm
    ((Nat.irreducible_iff_prime).mpr (Nat.prime_iff.mp hprime)),by
      intro e
      rw [e,Ideal.absNorm_bot] at nJ
      exact hp.ne_zero nJ.symm⟩
  have pJ : (p : 𝓞 F) ∈ J := by simpa only [nJ] using Ideal.absNorm_mem J
  obtain ⟨k,fk,ck,i,_,fi⟩ := reduction v hp nJ pJ
  obtain ⟨x,y,u,ht,_⟩ := integralRoots
  have fixed := fi x
  rw [principal_art v z rfl, one_smul] at fixed
  exact fun hm => ((fixed_test (reduceRoots i ht)).mp hm).1 fixed.symm

theorem missing_form (p : ℕ) (hp : p.Prime) (hn : 23 < p) (hm : Missing p) :
    ∃ a b : ℤ, (p:ℤ) = 2*a^2+a*b+3*b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have e := constant p hp hn
  rw [ite_eq_left hm, residue] at e
  have eq := congrArg (fun n : ℕ => (n : ZMod p)) e
  simp only [ZMod.natCast_zmod_val, Nat.cast_ofNat] at eq
  have dvd : (p:ℤ) ∣ delta p ^ 2 + 23 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination -eq
  have nd : ¬ (p:ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) h
    omega
  rcases CylinderThesis.Ellipse.isotropic_rep (Nat.prime_iff_prime_int.mp hp)
    (by exact_mod_cast hp.pos) nd dvd with ⟨⟨a,b⟩,ha⟩|⟨⟨a,b⟩,hb⟩
  · exact (principal_root p hp a b ha.symm hm).elim
  · exact ⟨a,b,hb.symm⟩

theorem form_missing (p : ℕ) (hp : p.Prime) (hn : 23 < p) (a b : ℤ)
    (hb : (p:ℤ) = 2*a^2+a*b+3*b^2) : Missing p := by
  let : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hd := signed p hp ho a b hb
  have h0 : (0:ZMod p) = 2*a^2+a*b+3*b^2 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hb
  have sq : -(delta p:ZMod p)^2 = 23 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (normWitness ho a b hb))
    linear_combination -((delta p:ZMod p)*b+(4*(a:ZMod p)+b))*hd + 8*h0
  have e := constant p hp hn
  rw [residue, sq, show (23:ZMod p) = ((23:ℕ) : ZMod p) by norm_num,
    ZMod.val_natCast, Nat.mod_eq_of_lt hn] at e
  by_contra h
  rw [ite_eq_right h] at e
  omega

theorem missing_iff_form (p : ℕ) (hp : p.Prime) (hn : 23 < p) :
    Missing p ↔ ∃ a b : ℤ, (p:ℤ) = 2*a^2+a*b+3*b^2 :=
  ⟨missing_form p hp hn, fun ⟨a,b,h⟩ => form_missing p hp hn a b h⟩
end OrbWinding.Price
end
/- §34.1, adapted from PhaseAdmit29, PhaseSigned29, PhaseOrdinary29, PhaseSeries29 and PhaseAbel29. -/
noncomputable section
namespace PrimeOrb.Continuous.Majorant
open Filter Real MeasureTheory FieldTarget AggregateReceiver
open OrbArithmetic OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Peak
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnFront
open scoped Classical Topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {P : ScaleParams} {q : ℕ}
section
variable (t : Scale q P)
def L := ⌊t.X * Real.exp (-P.c) / (t.b : ℝ)^2⌋₊
def V := ⌊t.X * (t.b : ℝ)^2⌋₊
def base := t.m^2 * t.b^97

theorem V_eq : V t = t.m^2 * t.b^102 := by
  have h : t.X * (t.b : ℝ)^2 = ((t.m^2 * t.b^102 : ℕ) : ℝ) := by
    rw [t.X_eq]
    push_cast
    ring
  rw [V, h, Nat.floor_natCast]

lemma base_le (hc : Real.exp P.c ≤ (t.b : ℝ)) : base t ≤ L t := by
  have hb : (0 : ℝ) < t.b := by exact_mod_cast t.b_pos
  have hm : (0 : ℝ) < t.m := by exact_mod_cast t.m_pos
  apply Nat.le_floor
  unfold base
  rw [t.X_eq, Real.exp_neg]
  push_cast
  field_simp
  exact hc
lemma V_pos : 0 < V t := by
  have := t.m_pos
  have := t.b_pos
  rw [V_eq]
  positivity

lemma V_power : V t = t.b ^ (P.J * 2 + 102) := by
  rw [V_eq, t.m_eq, pow_add, pow_mul]

end
def represented (p : Nat.Primes) : Prop :=
  23 < p.val ∧ ∃ a d : ℤ, 2*a^2 + a*d + 3*d^2 = p.val

def wt (p : Nat.Primes) : ℝ :=
  if represented p then Real.log p.val / (p.val - 1 : ℝ) / 2 else 0

lemma wt_nonneg (p : Nat.Primes) : 0 ≤ wt p := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have := Real.log_pos hp
  have := sub_pos.mpr hp
  unfold wt
  split <;> positivity
def ordinary (p : Nat.Primes) : ℝ :=
  if represented p then Real.log p.val / p.val / 2 else 0

def Closed (d : ℕ → ℝ) (t : Scale 2 P) (E : ℝ) : Prop :=
  (∀ n, L t ≤ n → n ≤ V t → 0 ≤ d n) ∧
  (∀ p : Nat.Primes, L t ≤ p.val → p.val ≤ V t →
    ordinary p ≤ d p.val / (6*p.val)) ∧
  ∀ a b : ℕ, L t ≤ a → a ≤ b → b ≤ V t →
    (∑ n ∈ Finset.Icc a b, d n / (6*n)) ≤ (Real.log b - Real.log a)/6 + E

def error (t : Scale 2 P) (C : ℝ) :=
  C*(1+Real.log (V t))^3 / Real.sqrt (L t)

theorem pay (P : ScaleParams) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ t in Scale.large 2 P, error t C ≤ P.c*((t.b:ℝ)/t.m)/512 := by
  filter_upwards [Scale.tendsto_b.eventually (eventually_ge_atTop (P.J * 2 + 103)),
    Scale.tendsto_b_real.eventually (eventually_ge_atTop (Real.exp P.c)),
    Scale.tendsto_b_real.eventually (eventually_ge_atTop (512*C/P.c))] with t h hc he'
  have hm : (0 : ℝ) < t.m := by exact_mod_cast t.m_pos
  have hb : (0 : ℝ) < t.b := by exact_mod_cast t.b_pos
  have h1 : (1 : ℝ) ≤ t.b := by exact_mod_cast t.b_pos
  have he : ((P.J * 2 + 102 : ℕ) : ℝ) ≤ t.b := by
    exact_mod_cast (show P.J * 2 + 102 ≤ t.b by omega)
  have hl : 1 + Real.log (V t) ≤ (t.b : ℝ)^2 := by
    rw [V_power, Nat.cast_pow, Real.log_pow]
    have ho := mul_le_mul_of_nonneg_right he (Real.log_nonneg h1)
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb) hb.le]

  have hv := Real.log_nonneg (show (1:ℝ) ≤ V t by exact_mod_cast V_pos t)
  have hs : (t.m:ℝ)*((t.b:ℝ)^2)^3 ≤ Real.sqrt (L t) := by
    apply Real.le_sqrt_of_sq_le
    have hL : (t.m:ℝ)^2 * (t.b:ℝ)^97 ≤ L t := by
      exact_mod_cast (show t.m^2*t.b^97 ≤ L t from base_le t hc)
    rw [mul_pow,← pow_mul,← pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) (by positivity)).trans hL
  calc
    _ ≤ C*((t.b:ℝ)^2)^3 / ((t.m:ℝ)*((t.b:ℝ)^2)^3) := by
      unfold error
      gcongr
    _ ≤ _ := by
      have hcost := (div_le_iff₀ P.c_pos).mp he'
      rw [show C*((t.b:ℝ)^2)^3 / ((t.m:ℝ)*((t.b:ℝ)^2)^3) = C / t.m by field_simp]
      field_simp
      linarith

def SeriesBound : Prop :=
  ∃ d : ℕ → ℝ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ P : ScaleParams, ∀ᶠ t in Scale.large 2 P, Closed d t (error t C)

theorem big (P : ScaleParams) :
    ∀ᶠ t in Scale.large 2 P, 3 ≤ L t ∧ t.m+1 ≤ L t := by
  filter_upwards [Scale.tendsto_b_real.eventually (eventually_ge_atTop (exp P.c))] with t h
  have le := base_le t h
  have b : t.m^2 ≤ base t := Nat.le_mul_of_pos_right _ (pow_pos t.b_pos _)
  have hi := b.trans le
  have hm : 2 ≤ t.m := t.m_ge
  constructor <;> nlinarith
/-- D n is the summatory discrepancy, including n. -/
def D (d : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.Icc 1 n, d i) - n

lemma D_step (d : ℕ → ℝ) (n : ℕ) :
    d (n+1) = 1 + D d (n+1) - D d n := by
  unfold D
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_add,Nat.cast_one]
  ring

theorem partial_sum (d : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {e : ℝ} (he : 0 ≤ e) (hd : ∀ k, a-1 ≤ k → k ≤ b → |D d k| ≤ e*k) :
    (∑ i ∈ Finset.Icc a b, d i / i) ≤
      (1+e)*(Real.log b-Real.log a)+1/a+e+D d b/b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hp : 0 < (a:ℝ) := by exact_mod_cast ha
    have lo := (abs_le.mp (hd (a-1) le_rfl (by omega))).1
    have step := D_step d (a-1)
    rw [Nat.sub_add_cancel ha] at step
    rw [Nat.cast_sub ha,Nat.cast_one] at lo
    rw [Finset.Icc_self, Finset.sum_singleton, sub_self, mul_zero, zero_add]
    field_simp
    linarith
  | succ b hab ih =>
    have hp : 0 < (b:ℝ) := by exact_mod_cast ha.trans hab
    have hh := (abs_le.mp (hd b (by omega) (by omega))).2
    have hl := Real.log_le_sub_one_of_pos (div_pos hp (by positivity : 0 < (b:ℝ)+1))
    rw [Real.log_div hp.ne' (by positivity)] at hl
    have hlog : 1/((b:ℝ)+1) ≤ Real.log ((b:ℝ)+1) - Real.log b := by
      rw [show 1/((b:ℝ)+1) = 1 - b/((b:ℝ)+1) by field_simp;ring]
      linarith
    have inc : D d b / b + d (b+1) / ((b:ℝ)+1) ≤
        (1+e)*(Real.log ((b:ℝ)+1) - Real.log b) + D d (b+1)/((b:ℝ)+1) := by
      apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left hlog
        (by positivity : 0 ≤ 1+e)) _)
      rw [D_step d b]
      field_simp
      linarith
    rw [Finset.sum_Icc_succ_top (by omega : a ≤ b+1),Nat.cast_add,Nat.cast_one]
    linarith only [inc,ih (fun k hk h => hd k hk (by omega))]

/-- A summatory estimate, uniform down to the integer just below L. -/
def PrefixBound : Prop :=
  ∃ d : ℕ → ℝ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ P : ScaleParams, ∀ᶠ t in Scale.large 2 P,
      (∀ n, L t ≤ n → n ≤ V t → 0 ≤ d n) ∧
      (∀ p : Nat.Primes, L t ≤ p.val → p.val ≤ V t →
        ordinary p ≤ d p.val / (6*p.val)) ∧
      ∀ k, L t - 1 ≤ k → k ≤ V t →
        |D d k| ≤ C * Real.sqrt k * (1+Real.log k)^2

theorem series (h : PrefixBound) : SeriesBound := by
  obtain ⟨d,C,hC,h⟩ := h
  have h0 := zero_le_one.trans hC
  refine ⟨d,C,hC,?_⟩
  intro P
  filter_upwards [h P, big P] with t ht hu
  obtain ⟨hn,hp,hd⟩ := ht
  refine ⟨hn,hp,?_⟩
  intro a b hl hab hv
  have hlo : 3 ≤ L t := hu.1
  have ha : 1 ≤ a := by omega
  have hL : (1:ℝ) ≤ L t := by exact_mod_cast (show 1 ≤ L t by omega)
  have hs := Real.sqrt_pos.mpr (zero_lt_one.trans_le hL)
  have hv' : 0 ≤ Real.log (V t) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ V t by omega))
  let e := 2*C*(1+Real.log (V t))^2 / Real.sqrt (L t)
  have he : 0 ≤ e := by unfold e; positivity
  have he' (k : ℕ) (hk : a-1 ≤ k) (hkb : k ≤ b) : |D d k| ≤ e*k := by
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hkk := zero_lt_one.trans_le hk1
    have hmul : Real.sqrt k * Real.sqrt (L t) ≤ 2*k := by
      rw [← Real.sqrt_mul hkk.le]
      apply Real.sqrt_le_iff.mpr
      have hb : (L t:ℝ) ≤ 2*k := by exact_mod_cast (show L t ≤ 2*k by omega)
      exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left hb hkk.le]⟩
    have hh := Real.log_le_log hkk (Nat.cast_le.mpr (hkb.trans hv))
    have hklog := Real.log_nonneg hk1
    apply (hd k (by omega) (hkb.trans hv)).trans
    unfold e
    rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    calc
      _ = C*(Real.sqrt k*Real.sqrt (L t))*(1+Real.log k)^2 := by ring
      _ ≤ C*(2*k)*(1+Real.log (V t))^2 := by gcongr
      _ = _ := by ring

  have htop := partial_sum d ha hab he he'
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb : (0:ℝ) < b := by exact_mod_cast ha.trans hab
  have htail := (div_le_iff₀ hb).mpr (abs_le.mp (he' b (by omega) le_rfl)).2
  have hsmall : 1/(a:ℝ) ≤ e := by
    have hs' : Real.sqrt (L t) ≤ (a:ℝ) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,(Nat.cast_le.mpr hl).trans (by nlinarith only [ha1])⟩
    unfold e
    exact div_le_div₀ (by positivity) (by
      have h2 : 1 ≤ (1+Real.log (V t))^2 := one_le_pow₀ (by linarith only [hv'])
      exact one_le_mul_of_one_le_of_one_le (by linarith only [hC]) h2)
      hs hs'
  have hlog := Real.log_le_log hb (Nat.cast_le.mpr hv)
  have hmul := mul_le_mul_of_nonneg_left (show Real.log b - Real.log a ≤ Real.log (V t) by
    linarith only [hlog,Real.log_nonneg ha1]) he
  have hcost : e*(1+Real.log (V t)) = 2*error t C := by unfold e error;ring
  rw [show (∑ n ∈ Finset.Icc a b, d n / (6*n)) = (∑ n ∈ Finset.Icc a b,d n/n)/6 by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by ring]
  linarith only [htop,htail,hsmall,hmul,hcost,mul_nonneg he hv',he]
#print axioms partial_sum
#print axioms pay
#print axioms series

theorem ordinary_sum {d : ℕ → ℝ} (t : Scale 2 P) {E : ℝ} (h : Closed d t E)
    (he : 0 ≤ E) (S : Finset Nat.Primes) {a₀ : ℝ}
    (info : ∀ p ∈ S, L t ≤ p.val ∧ p.val ≤ V t ∧ a₀ ≤ log p.val ∧ log p.val ≤ a₀+P.c) :
    ∑ p ∈ S, ordinary p ≤ P.c/6 + E := by
  let T := S.image (fun q => q.val)
  by_cases ht : T.Nonempty
  swap
  · have e : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hs => ht (hs.image _))
    rw [e,Finset.sum_empty]
    have := P.c_pos
    positivity
  let a := T.min' ht
  let b := T.max' ht
  have facts (n : ℕ) (hn : n ∈ T) :
      L t ≤ n ∧ n ≤ V t ∧ a₀ ≤ log n ∧ log n ≤ a₀+P.c := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    exact info p hp
  have ha := facts a (T.min'_mem ht)
  have hb := facts b (T.max'_mem ht)
  have hab : a ≤ b := T.min'_le _ (T.max'_mem ht)
  have sub : T ⊆ Finset.Icc a b := fun n hn =>
    Finset.mem_Icc.mpr ⟨T.min'_le n hn,T.le_max' n hn⟩
  calc
    _ ≤ ∑ q ∈ S, d q.val / (6*q.val) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hi := facts q.val (Finset.mem_image_of_mem _ hq)
      exact h.2.1 q hi.1 hi.2.1
    _ = ∑ n ∈ T, d n / (6*n) := by
      unfold T
      have inj : Set.InjOn (fun p : Nat.Primes => p.val) ↑S := Nat.Primes.coe_nat_injective.injOn
      rw [Finset.sum_image inj]
    _ ≤ ∑ n ∈ Finset.Icc a b, d n / (6*n) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg sub fun n hn _ => ?_
      have h' := Finset.mem_Icc.mp hn
      exact div_nonneg (h.1 _ (ha.1.trans h'.1) (h'.2.trans hb.2.1)) (by positivity)
    _ ≤ _ := (h.2.2 a b ha.1 hab hb.2.1).trans (by linarith only [ha.2.2.1,hb.2.2.2])

theorem plus_le {m : ℕ} (hm : 0 < m) (p : Nat.Primes) (hp : m+1 ≤ p.val) :
    wt p ≤ (1 + 1/(m:ℝ))*ordinary p := by
  have h : (m:ℝ)+1 ≤ p.val := by exact_mod_cast hp
  have hh : (0:ℝ) < m := by exact_mod_cast hm
  have up : 1 < (p.val:ℝ) := by linarith
  have l := Real.log_pos up
  have h1 := sub_pos.mpr up
  have h2 := zero_lt_one.trans up
  unfold wt ordinary
  split
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right h l.le]
  · simp

theorem small_sum {d : ℕ → ℝ} (t : Scale 2 P) {E : ℝ} (h : Closed d t E)
    (he : 0 ≤ E) (hm : t.m+1 ≤ L t) (payE : E ≤ P.c*((t.b:ℝ)/t.m)/512)
    (S : Finset Nat.Primes) {a₀ : ℝ}
    (info : ∀ p ∈ S, L t ≤ p.val ∧ p.val ≤ V t ∧ a₀ ≤ log p.val ∧ log p.val ≤ a₀+P.c) :
    ∑ p ∈ S, wt p ≤ P.c/6 + P.c*((t.b:ℝ)/t.m)/2 := by
  have pos : (0:ℝ) < t.m := by exact_mod_cast t.m_pos
  have b1 : (1:ℝ) ≤ t.b := by exact_mod_cast t.b_pos
  have m1 : (1:ℝ) ≤ t.m := by exact_mod_cast t.m_pos
  have pc := P.c_pos
  have ef : 1/(t.m:ℝ) ≤ 1 := (div_le_one pos).mpr m1
  have b : 1/(t.m:ℝ) ≤ (t.b:ℝ)/t.m := div_le_div_of_nonneg_right b1 pos.le
  calc
    _ ≤ ∑ p ∈ S, (1 + 1/(t.m:ℝ))*ordinary p :=
      Finset.sum_le_sum fun p hp => plus_le t.m_pos p (hm.trans (info p hp).1)
    _ ≤ (1 + 1/(t.m:ℝ))*(P.c/6+E) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ordinary_sum t h he S info) (by positivity)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right ef he,mul_le_mul_of_nonneg_left b pc.le]

#print axioms ordinary_sum
#print axioms plus_le
#print axioms small_sum
/-- The same endpoints used in the signed swap, now with the
coefficient hypotheses required only between the two integer floors. -/
theorem ranges (t : Scale 2 P) {i : ℝ × ℝ} (hi : i ∈ t.H.intervals)
    (v : ℝ) (hv : v ∈ logs t.core)
    (p : Nat.Primes) (hp : p ∈ betweenPrimes
      (exp (v-(log i.1-log t.X+P.c))) (exp (v-(log i.1-log t.X)))) :
    L t ≤ p.val ∧ p.val ≤ V t ∧
      v-(log i.1-log t.X+P.c) ≤ log p.val ∧
      log p.val ≤ v-(log i.1-log t.X+P.c)+P.c := by
  rw [betweenPrimes,Finset.mem_sdiff,mem_lower,mem_lower,log_exp,log_exp,not_lt] at hp
  change log p.val < v-(log i.1-log t.X) ∧ v-(log i.1-log t.X+P.c) ≤ log p.val at hp
  have hb : 0 < (t.b:ℝ) := by exact_mod_cast t.b_pos
  have hx := t.X_pos
  have hp' : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have eh := t.regH.subset (t.H.interval_subset hi ⟨le_rfl,(t.H.lt i hi).le⟩)
  have ev := t.regL.subset (t.regL.core_subset hv)
  have bl := log_le_log (by positivity : 0 < 1/(t.b:ℝ)) eh.1
  have bu := log_le_log (t.H.pos i hi) eh.2
  have vl := log_le_log (by positivity : 0 < 1/(t.b:ℝ)) ev.1
  have vu := log_le_log (exp_pos v) ev.2
  rw [one_div,log_inv] at bl
  rw [one_div,log_inv,log_exp] at vl
  rw [log_exp] at vu
  refine ⟨?_,?_,hp.2,by linarith [hp.1]⟩
  · have lower : t.X*exp (-P.c)/(t.b:ℝ)^2 ≤ p.val := by
      rw [← log_le_log_iff (by positivity) hp',log_div (by positivity) (by positivity),
        log_mul hx.ne' (by positivity),log_exp,log_pow]
      push_cast
      linarith [hp.2]
    exact (Nat.floor_mono lower).trans_eq (Nat.floor_natCast p.val)
  · apply Nat.le_floor
    rw [← log_le_log_iff hp' (by positivity),log_mul hx.ne' (by positivity),log_pow]
    push_cast
    linarith [hp.1]

def Plus (q : ℕ) : Prop :=
  ∀ P : ScaleParams, ∀ᶠ t in Scale.large q P,
    ∃ v ∈ logs t.H, t.core.weight (exp v/t.X) wt < log q/6 + (t.b:ℝ)/t.m

theorem local_dip {d : ℕ → ℝ} (t : Scale 2 P) {E : ℝ} (h : Closed d t E)
    (he : 0 ≤ E) (hm : t.m+1 ≤ L t) (payE : E ≤ P.c*((t.b:ℝ)/t.m)/512)
    {i : ℝ × ℝ} (hi : i ∈ t.H.intervals) :
    ∃ v ∈ Set.Ioo (log i.1) (log i.1+P.c),
      t.core.weight (exp v/t.X) wt < log 2/6 + (t.b:ℝ)/t.m := by
  let l := log i.1-log t.X
  let U := P.c/6 + P.c*((t.b:ℝ)/t.m)/2
  have hc := P.c_pos
  have hX := t.X_pos
  have hb : 0 < (t.b:ℝ) := by exact_mod_cast t.b_pos
  have hM : 0 < (t.m:ℝ) := by exact_mod_cast t.m_pos
  have up : 0 < U := by unfold U; positivity
  have sub := t.regL.core_subset.trans t.regL.subset
  obtain ⟨i1,i2,eq⟩ := interchange sub l (l+P.c) wt
  have hi' : (∫ v in logs t.core, slice wt l (l+P.c) v) ≤ t.core.logLength * U := by
    have b := setIntegral_mono_on i2 (integrableOn_const (C := U) (finite_logs t.core))
      (logs_measurable t.core) (fun v hv => small_sum t h he hm payE _ (ranges t hi v hv))
    rw [setIntegral_const,real_logs,smul_eq_mul] at b
    exact b
  have hl : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have core : t.core.logLength ≤ log 2 := by simpa using TurnMean.core_le t
  have strict : t.core.logLength * U < P.c * (log 2/6 + (t.b:ℝ)/t.m) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right core up.le)
    unfold U
    have g : 0 < P.c*((t.b:ℝ)/t.m) := by positivity
    linarith [mul_le_mul_of_nonneg_right hl g.le]
  by_contra! high
  have low : (∫ _ in Set.Ioo l (l+P.c), log 2/6 + (t.b:ℝ)/t.m) ≤
      ∫ z in Set.Ioo l (l+P.c), t.core.weight (exp z) wt := by
    apply setIntegral_mono_on (integrableOn_const (by simp))
      (i1.mono_set Set.Ioo_subset_Ioc_self) measurableSet_Ioo
    intro z hz
    have vv : z+log t.X ∈ Set.Ioo (log i.1) (log i.1+P.c) := by
      unfold l at hz
      constructor <;> linarith [hz.1,hz.2]
    have b := high _ vv
    rw [exp_add,exp_log hX,mul_div_cancel_right₀ _ hX.ne'] at b
    exact b
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le (le_add_of_nonneg_right hc.le),
    add_sub_cancel_left,Measure.restrict_congr_set Ioo_ae_eq_Ioc,eq] at low
  exact strict.not_ge (low.trans hi')

theorem plus_of_series (h : SeriesBound) : Plus 2 := by
  obtain ⟨d,C,hC,hd⟩ := h
  intro P
  have h0 := zero_le_one.trans hC
  filter_upwards [hd P,big P,pay P C h0] with t ht hb he
  have vp : (1:ℝ) ≤ V t := by exact_mod_cast V_pos t
  have vl := log_nonneg vp
  have en : 0 ≤ error t C := by unfold error; positivity
  obtain ⟨i,hi⟩ := first_exists t
  obtain ⟨v,hv,low⟩ := local_dip t ht en hb.2 he hi.1
  exact ⟨v,inside t hi.1 (Set.Ioo_subset_Ioc_self hv),by simpa using low⟩

theorem majorant (h : SeriesBound) : ∃ q : ℕ, 1 < q ∧ Plus q :=
  ⟨2,by decide,plus_of_series h⟩

#print axioms ranges
#print axioms local_dip
#print axioms plus_of_series
#print axioms majorant
end PrimeOrb.Continuous.Majorant
end
noncomputable section
namespace PrimeOrb.Continuous
open Real Filter MeasureTheory FieldTarget AggregateReceiver
open OrbArithmetic.Points
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnFront
open scoped Topology
set_option maxHeartbeats 1200000
local notation "K₀" => Discriminant23GaloisField

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

/-- The point condition at a single scale, in the logarithmic coordinate. -/
def dip (δ : ℝ) : Prop :=
  ∃ v ∈ logs s.H, Paper.turnMass s (exp v) < log q + δ
def test (q J : ℕ) (Δ : ℕ → ℝ) : Prop :=
  ∀ P : ScaleParams, P.J = J → ∀ᶠ s in Scale.large q P, dip s (Δ s.b)
def original (J b : ℕ) : ℝ := 6*(b:ℝ)/((b:ℝ)^J)

open SuperZetaResearch.Discriminant23SplitMass Plane23.Patch23
theorem Majorant.form (p : Nat.Primes) (hp : 23 < p.val) :
    Majorant.represented p ↔ Missing p.val := by
  rw [Majorant.represented, and_iff_right hp, OrbWinding.Price.missing_iff_form _ p.property hp]
  exact exists_congr fun a => exists_congr fun b => eq_comm

theorem Majorant.scalar_le (p : Nat.Primes) (h : 23 < p.val) :
    OrbCarry.scalar p ≤ Majorant.wt p := by
  classical
  have ht := Majorant.form p h
  unfold OrbCarry.scalar Majorant.wt
  rw [OrbCarry.constant p.val p.property h]
  by_cases hm : Missing p.val
  · rw [ite_eq_left hm,ite_eq_left (ht.mpr hm)]
    have big : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
    have pos := sub_pos.mpr big
    have hlog := Real.log_pos big
    unfold dLog
    push_cast
    field_simp
    all_goals nlinarith
  · simp [hm,mt ht.mp hm]

theorem Majorant.test_of_plus {q : ℕ} (h : Majorant.Plus q) (J : ℕ) :
    test q J (original J) := by
  intro P hJ
  filter_upwards [h P, Scale.tendsto_m.eventually (eventually_gt_atTop 23)] with t ht hm
  obtain ⟨v,hv,low⟩ := ht
  have he : exp v ∈ t.H.carrier := hv
  have comp : t.core.weight (exp v/t.X) (derivedAverage K₀) ≤
      t.core.weight (exp v/t.X) Majorant.wt := by
    rw [OrbCarry.band hm he]
    apply Finset.sum_le_sum
    intro p hp
    exact Majorant.scalar_le p (hm.trans_le (Pullback.escape he hp))
  have g := lt_of_le_of_lt comp low
  refine ⟨v,hv,?_⟩
  rw [Paper.turn_band _ _ he,original,← hJ,← Nat.cast_pow,← t.m_eq,mul_div_assoc]
  linarith only [g]

theorem Majorant.original_one (h : ∃ q : ℕ, 1 < q ∧ Majorant.Plus q) :
    ∃ q : ℕ, 1 < q ∧ ∀ J : ℕ, 100000 ≤ J → test q J (original J) := by
  obtain ⟨q,hq,h⟩ := h
  exact ⟨q,hq,fun J _ => Majorant.test_of_plus h J⟩

theorem Majorant.original_two (h : Majorant.PrefixBound) (J : ℕ) :
    test 2 J (original J) :=
  Majorant.test_of_plus (Majorant.plus_of_series (Majorant.series h)) J

#print axioms Majorant.test_of_plus
#print axioms Majorant.original_one
#print axioms Majorant.original_two
end PrimeOrb.Continuous

end
noncomputable section
namespace PrimeOrb.Continuous
open Real Filter Finset FieldTarget AggregateReceiver
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
-- Use the coefficient definition from OrbCoefficients30.

/-- The nonnegative *prescribed* coefficients of Lemma 25.1. The identification
of their series with the logarithmic derivative is a separate assertion. -/
def presents (n : ℕ) (u : ℕ × ℕ) :=
  Nat.Prime u.1 ∧ 0 < u.2 ∧ n = u.1 ^ u.2

def localValue (p j : ℕ) : ℝ :=
  if p ≠ 23 ∧ Sextic.tag23 p = 2 ∧ ¬ 3 ∣ j then 3 * log p else 0

def coeff (n : ℕ) : ℝ :=
  if h : ∃ u, presents n u then localValue h.choose.1 h.choose.2 else 0

theorem coeff_power {p j : ℕ} (hp : p.Prime) (hj : 0 < j) :
    coeff (p^j) = localValue p j := by
  have h : ∃ u, presents (p^j) u := ⟨(p,j),hp,hj,rfl⟩
  rw [coeff,dite_eq_left h]
  obtain ⟨hr,hs,he⟩ := h.choose_spec
  obtain ⟨e,f⟩ := hp.pow_inj' hr hj.ne' hs.ne' he
  rw [← e,← f]

theorem coeff_off {n : ℕ} (h : ¬ ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ n = p^j) :
    coeff n = 0 := by
  refine dite_eq_right ?_
  exact fun ⟨u,hu⟩ => h ⟨u.1,u.2,hu⟩

theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  unfold coeff
  split
  · rename_i h
    have hp := log_pos (show 1 < (h.choose.1:ℝ) by exact_mod_cast h.choose_spec.1.one_lt)
    unfold localValue
    split <;> positivity
  · exact le_rfl
namespace Majorant
open SuperZetaResearch.Discriminant23SplitMass NumberField
open Plane23.Patch23

theorem represented_tag (p : Nat.Primes) (hp : 23 < p.val) :
    represented p ↔ Sextic.tag23 p.val = 2 := by
  have hm : represented p ↔ Missing p.val :=
    form p hp
  have test : Missing p.val ↔ (discriminant23CubicRootCount p.val : ℤ) = 0 := by
    rw [OrbCarry.missing_iff _ p.property]
    simp
  have val_two (a : Fin 3) : a = 2 ↔ a.val = 2 := by
    constructor
    · rintro rfl
      rfl
    · exact fun e => Fin.ext e
  rw [hm,test,discriminant23CubicRootCount_eq_split_indicators p.property hp.ne',val_two]
  unfold Sextic.tag23
  by_cases hk : rationalPrimeSplitsCompletely Discriminant23GaloisField p.val <;>
    by_cases hf : rationalPrimeSplitsCompletely (discriminant23QuadraticSubfield : Type) p.val <;>
      norm_num [hk,hf]

theorem ordinary_coeff (p : Nat.Primes) (hp : 23 < p.val) :
    ordinary p = coeff p.val / (6*p.val) := by
  have ep : coeff p.val = localValue p.val 1 := by
    simpa only [pow_one] using coeff_power p.property (by decide : 0 < 1)
  have h0 : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  rw [ordinary,ep,localValue]
  by_cases hr : represented p
  · rw [ite_eq_left hr,ite_eq_left ⟨hp.ne',(represented_tag p hp).mp hr,by decide⟩]
    field_simp
    ring
  · rw [ite_eq_right hr,ite_eq_right (fun h => hr ((represented_tag p hp).mpr h.2.1))]
    simp

theorem weight_identity (p : Nat.Primes) (hp : 23 < p.val) :
    TurnMean.turn p/6 = (1-1/(p.val:ℝ))*ordinary p ∧
    ordinary p = coeff p.val/(6*p.val) ∧
    ordinary p = (1-1/(p.val:ℝ))*wt p := by
  have h : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have he := sub_pos.mpr h
  have hp0 := zero_lt_one.trans h
  refine ⟨?_,ordinary_coeff p hp,?_⟩
  · rw [TurnMean.turn,Sextic.average p hp.ne',ClassRows.turn,dLog,ordinary]
    by_cases tag : Sextic.tag23 p.val = 2
    · rw [ite_eq_left tag,ite_eq_left ((represented_tag p hp).mpr tag)]
      field_simp
    · rw [ite_eq_right tag,ite_eq_right (mt (represented_tag p hp).mp tag)]
      ring
  · unfold ordinary wt
    split
    · field_simp
    · simp

theorem prefix_of_sharp {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ᶠ k : ℕ in atTop, |D coeff k| ≤ C * √k * (1+log k)^2) : PrefixBound := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨coeff,C,hC,?_⟩
  intro P
  filter_upwards [big P,Scale.tendsto_m.eventually (eventually_ge_atTop (N+23))] with t ht hm
  have e := ht.2
  refine ⟨fun n _ _ => coeff_nonneg n,fun p hp _ => (ordinary_coeff p (by omega)).le,?_⟩
  exact fun k hk _ => hN k (by omega)

#print axioms represented_tag
#print axioms ordinary_coeff
#print axioms weight_identity
#print axioms prefix_of_sharp
end Majorant
end PrimeOrb.Continuous






end
noncomputable section
namespace PrimeOrb.Continuous
open Real Filter MeasureTheory FieldTarget AggregateReceiver
open OrbArithmetic.Points
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open PrimeOrb.TurnFront
open scoped Topology
set_option maxHeartbeats 1200000
local notation "K₀" => Discriminant23GaloisField

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)
theorem dip_iff :
    dip s (6*(s.b:ℝ)/s.m) ↔
      ¬ BandExcess s.b s.m q s.H s.core 6 (derivedAverage K₀) := by
  constructor
  · rintro ⟨y,hy,lt⟩ bad
    have hm : exp y ∈ s.H.carrier := hy
    rw [Paper.turn_band _ _ hm,mul_div_assoc] at lt
    have contra := bad _ hm
    rw [show Xval s.b s.m = s.X from rfl] at contra
    norm_num at contra
    linarith only [lt,contra]
  · intro good
    unfold BandExcess at good
    push Not at good
    obtain ⟨x,hx,lt⟩ := good
    have pos : 0 < x := lt_of_lt_of_le (by have := s.b_pos; positivity) (s.regH.subset hx).1
    refine ⟨log x,show exp (log x) ∈ s.H.carrier by rwa [exp_log pos],?_⟩
    rw [exp_log pos,Paper.turn_band _ _ hx,mul_div_assoc]
    rw [show Xval s.b s.m = s.X from rfl] at lt
    norm_num at lt
    linarith only [lt]

/-- The full quantifiers in Corollary 21.2 coincide with those of the receiver. -/
theorem all_exponents_iff :
    (∃ q : ℕ, 1 < q ∧ ∀ J : ℕ, 100000 ≤ J → test q J (original J)) ↔
    AggregateNoExcess K₀ := by
  unfold AggregateNoExcess
  rw [discriminant23_galois_field_finrank]
  constructor
  · rintro ⟨q,hq,h⟩
    refine ⟨q,hq,?_⟩
    intro P
    filter_upwards [h P.J P.J_large P rfl] with s low
    apply (dip_iff s).mp
    rw [s.m_eq,Nat.cast_pow]
    exact low
  · rintro ⟨q,hq,h⟩
    refine ⟨q,hq,?_⟩
    intro J _ P hp
    filter_upwards [h P] with s low
    have d := (dip_iff s).mpr low
    rw [s.m_eq,Nat.cast_pow,hp] at d
    exact d
end PrimeOrb.Continuous
end
/- II. Cofinal selection and real sign. -/
/- Quadratic strip, from Quadratic/Quadratic30.lean -/
namespace PrimeOrb.Continuous
open FieldTarget ArtinPrimitiveRootsConjecture
open DedekindZetaZeroFree.AbelianQuotient
open OAI.NumberTheory.ExtendedRiemannHypothesis

local notation "Kquad" => (FieldTarget.discriminant23QuadraticSubfield : Type)

/-- A quadratic zero would force the completed signed base reading to
vanish. Its real part is at most −3/13 on the entire low strip. -/
theorem quadratic_band {g : ℂ → ℂ} (hg : IsContinuation Kquad g)
    {z : ℂ} (hl : 0 < z.re) (hu : z.re < 1) (hi : |z.im| ≤ 7 / 6) :
    g z ≠ 0 := by
  have hone : z ≠ 1 := by rintro rfl; norm_num at hu
  have hG : IsDedekindZeta Kquad (meromorphicZeta g) :=
    ⟨fun _ hs => (hg.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hg.meromorphicZeta_eq hs⟩
  intro hz
  have hzero : mixedThetaContinuation Kquad z = 0 := by
    rw [continuation_eq_off_one (mixedThetaContinuation_isDedekind Kquad) hG hone,
      meromorphicZeta, hz, zero_div]
  have bound := re_discriminant23_signed_base_le_on_wide_strip hl hu hi
  rw [(mixedThetaSignedReading_zero_iff Kquad z hl hu).mpr hzero] at bound
  norm_num at bound

/-- WindowChoice.tex:224–234. The low-strip certificate in fact covers
every real point of the open strip. -/
theorem quadratic_nonzero {g : ℂ → ℂ}
    (hg : OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation
      (FieldTarget.discriminant23QuadraticSubfield : Type) g)
    {x : ℝ} (hx : 1/2 < x) (hu : x < 1) : g x ≠ 0 :=
  quadratic_band hg (by simpa using (show 0 < x by linarith)) (by simpa using hu) (by norm_num)

#print axioms quadratic_band
#print axioms quadratic_nonzero

end PrimeOrb.Continuous

/- Cofinal order criterion -/
/-!
The necessity of order cancellation from the original inequalities on
an unbounded set of fixed exponents. The selected-interval lemma
cofinal_obstruction is the proof of PrimeOrb.Single.dense in OrbSingle.lean.
It uses the earlier boundary, which suffices in this cofinal argument.
This file does not use a fixed-J optimal boundary.
-/
noncomputable section
namespace PrimeOrb.Continuous
open Filter Real FieldTarget AggregateReceiver NumberField
open FieldTarget.PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
variable {d : ℕ} {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {z : ℂ}

theorem cofinal_obstruction (h : PrimeAnalytic w r d)
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    {J : ℕ} (hj : 100000 ≤ J)
    (hit : 1/2 + 51 / (2*(J:ℝ)+100) < z.re) (hu : z.re < 1) (hne : r z ≠ 0) :
    ∃ P : ScaleParams, P.J = J ∧ ∀ q : ℕ, 1 < q →
      ∀ᶠ k : ℕ in atTop, ∃ s : Scale q P, s.b = q^k ∧
        BandExcess s.b s.m q s.H s.core d w := by
  obtain ⟨c,hc,late⟩ := AxisMean.select (w := fun _ : Unit => w)
    (fun _ => h.nonneg) (fun _ => h.le) (r := r) (d := d) (by simpa using h) sign
    (by omega : 0 < J) hit hu hne
  let P : ScaleParams := ⟨J,hj,c,hc⟩
  refine ⟨P,rfl,fun q hq => ?_⟩
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  filter_upwards [ht.eventually (eventually_ge_atTop 2),ht.eventually (late q hq),
    ht.eventually (OrbitAny.rounded q J hq)] with k hb hs hround
  obtain ⟨_,H,hH,hsm⟩ := hs
  obtain ⟨L,core,hL,hex⟩ := hround H _ _ hH.subset h.nonneg h.le hsm
  exact ⟨⟨q^k,(q^k)^J,k*J,hb,rfl,(pow_mul ..).symm,L,core,H,hL,hH⟩,rfl,hex⟩

/-- The threshold in the hypothesis depends on the selected J, q and c.
One may even choose q after c in this formulation. -/
def cofinalTests : Prop :=
  ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ 100000 ≤ J ∧
    ∀ P : ScaleParams, P.J = J → ∃ q : ℕ, 1 < q ∧
      ∀ᶠ s in Scale.large q P, ¬ BandExcess s.b s.m q s.H s.core 6 (derivedAverage L23)

theorem cofinal_of_receiver (ha : AggregateNoExcess L23) : cofinalTests := by
  unfold AggregateNoExcess at ha
  rw [discriminant23_galois_field_finrank] at ha
  obtain ⟨q,hq,late⟩ := ha
  intro N
  exact ⟨max N 100000, le_max_left _ _, le_max_right _ _, fun P _ => ⟨q,hq,late P⟩⟩

theorem cofinal_zero {r : ℂ → ℂ}
    (h : PrimeAnalytic (derivedAverage L23) r 6)
    (sign : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (r x).re)
    (test : cofinalTests)
    (hl : 1/2 < z.re) (hu : z.re < 1) : r z = 0 := by
  by_contra hn
  have gap : 0 < z.re - 1/2 := sub_pos.mpr hl
  obtain ⟨N,hN⟩ := exists_nat_gt (51/(z.re-1/2))
  obtain ⟨J,hJ,hj,good⟩ := test N
  have hj' : (N:ℝ) ≤ J := by exact_mod_cast hJ
  have hit : 1/2 + 51/(2*(J:ℝ)+100) < z.re := by
    rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity),mul_comm,
      ← div_lt_iff₀ gap]
    linarith [Nat.cast_nonneg (α := ℝ) J]
  obtain ⟨P,e,bad⟩ := cofinal_obstruction h sign hj hit hu hn
  obtain ⟨q,hq,ok⟩ := good P e
  rw [Scale.large,eventually_comap] at ok
  have late := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually ok
  obtain ⟨k,hk,s,sk,contra⟩ := (late.and (bad q hq)).exists
  exact hk s sk contra

/-- The pole at one is excluded. -/
def orderMatch (f F : ℂ → ℂ) (β : ℝ) :=
  ∀ z : ℂ, β < z.re → z.re < 1 →
    meromorphicOrderAt f z = 3 * meromorphicOrderAt F z

theorem remove_one {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}
    (hf : IsContinuation K f) {s : ℂ} (hs : s ≠ 1) :
    meromorphicOrderAt (meromorphicZeta f) s = meromorphicOrderAt f s := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z-1) s := analyticAt_id.sub analyticAt_const
  change meromorphicOrderAt (f / (fun z : ℂ => z-1)) s = _
  rw [meromorphicOrderAt_div (hf.entire.analyticAt _).meromorphicAt ha.meromorphicAt,
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (sub_ne_zero.mpr hs),sub_zero]

theorem match_of_cofinal {f F : ℂ → ℂ} (hf : IsContinuation L23 f)
    (hF : IsContinuation F23 F)
    (tests : cofinalTests) : orderMatch f F (1/2) := by
  have nz : Nonempty (Layer Sextic.inc) := Fintype.card_pos_iff.mp (by
    rw [Sextic.count]; decide)
  have an := AxisLayer.analytic Sextic.inc hf hF nz
  rw [← Sextic.mean23,discriminant23_galois_field_finrank] at an
  have sign (x : ℝ) (hx : 1/2 < x) (hu : x < 1) :
      0 ≤ (AxisLayer.residue Sextic.inc f F x).re := by
    have h1 : (x:ℂ) ≠ 1 := by exact_mod_cast hu.ne
    have hn : meromorphicZeta F x ≠ 0 := mt (meromorphicZeta_zero_iff h1).mp
      (quadratic_nonzero hF hx hu)
    have h0 : orderPerDegree F23 F x = 0 := by
      simp [orderPerDegree, WithTop.untop₀_eq_zero, hF.order_ne_top,
        (hF.meromorphicNFAt x).meromorphicOrderAt_eq_zero_iff, hn]
    rw [AxisLayer.residue,h0,sub_zero,Sextic.count]
    norm_num
    exact div_nonneg (order_nonneg hf (show (x:ℂ).re < 1 from hu)) (by norm_num)
  intro z hl hu
  have z1 : z ≠ 1 := by rintro rfl; simp at hu
  have zero := cofinal_zero an sign tests hl hu
  rw [AxisLayer.residue,Sextic.count,orderPerDegree,orderPerDegree,
    discriminant23QuadraticSubfield_finrank,discriminant23_galois_field_finrank] at zero
  have e : (meromorphicOrderAt (meromorphicZeta f) z).untop₀ =
      3 * (meromorphicOrderAt (meromorphicZeta F) z).untop₀ := by
    apply (Int.cast_injective (α := ℂ))
    push_cast at zero ⊢
    linear_combination 12 * zero
  rw [← remove_one hf z1, ← remove_one hF z1]
  have e' := congrArg (fun n : ℤ => (n : WithTop ℤ)) e
  simpa [WithTop.coe_untop₀_of_ne_top (hf.order_ne_top z),
    WithTop.coe_untop₀_of_ne_top (hF.order_ne_top z)] using e'

end PrimeOrb.Continuous
#print axioms PrimeOrb.Continuous.cofinal_obstruction
#print axioms PrimeOrb.Continuous.cofinal_of_receiver
#print axioms PrimeOrb.Continuous.cofinal_zero
#print axioms PrimeOrb.Continuous.remove_one
#print axioms PrimeOrb.Continuous.match_of_cofinal

end

/- III. Pole order of the combined series. -/
noncomputable section
namespace PrimeOrb.Continuous
open Filter Complex
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
variable {K23 L23 : Type} [Field K23] [NumberField K23] [Field L23] [NumberField L23]
variable {f g F q : ℂ → ℂ} {β : ℝ}


/-- The meromorphic function of §26. Its order depends only on the punctured germ. -/
def combined (f F : ℂ → ℂ) (s : ℂ) :=
  (1/2:ℂ)*logDeriv (meromorphicZeta f) s - (3/2:ℂ)*logDeriv (meromorphicZeta F) s

def noPole (f F : ℂ → ℂ) (β : ℝ) :=
  ∀ z : ℂ, β < z.re → z.re < 1 → 0 ≤ meromorphicOrderAt (combined f F) z

theorem joint_order {z : ℂ} (hf : IsContinuation L23 f) (hF : IsContinuation K23 F)
    (hz : z ≠ 1) :
    0 ≤ meromorphicOrderAt (combined f F) z ↔
      meromorphicOrderAt f z = 3 * meromorphicOrderAt F z := by
  let u := meromorphicZeta f
  let v := meromorphicZeta F
  have a : AnalyticAt ℂ u z := hf.analyticAt hz
  have b : AnalyticAt ℂ v z := hF.analyticAt hz
  have hu : meromorphicOrderAt u z ≠ ⊤ := hf.order_ne_top z
  have hv : meromorphicOrderAt v z ≠ ⊤ := hF.order_ne_top z
  have nz {g : ℂ → ℂ} (ag : AnalyticAt ℂ g z) (ng : meromorphicOrderAt g z ≠ ⊤) :
      ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 :=
    ag.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => ng (meromorphicOrderAt_eq_top_iff.mpr (h.filter_mono nhdsWithin_le_nhds)))
  let Q := u / v^3
  have hm : MeromorphicAt Q z := a.meromorphicAt.div (b.pow 3).meromorphicAt
  have hr : MeromorphicAt (logDeriv Q) z := hm.deriv.div hm
  have eq : combined f F =ᶠ[𝓝[≠] z] ((fun _ => (1/2:ℂ)) * logDeriv Q) := by
    filter_upwards [nz a hu,nz b hv, a.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      b.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with y au bv ay by'
    have eqv : v^3 = (fun s => v s ^ 3) := funext fun x => Pi.pow_apply v 3 x
    rw [Pi.mul_apply]
    unfold Q
    rw [eqv, logDeriv_div (f := u) (g := fun s => v s ^ 3) y au (pow_ne_zero 3 bv)
      ay.differentiableAt (by'.differentiableAt.pow 3), logDeriv_fun_pow by'.differentiableAt]
    simp only [combined, u, v]
    push_cast
    ring
  have ho : meromorphicOrderAt Q z = meromorphicOrderAt f z - 3 * meromorphicOrderAt F z := by
    rw [← remove_one hf hz,← remove_one hF hz]
    unfold Q
    rw [meromorphicOrderAt_div a.meromorphicAt (b.pow 3).meromorphicAt,
      meromorphicOrderAt_pow b.meromorphicAt]
    norm_num [u,v]
  have hn : meromorphicOrderAt Q z ≠ ⊤ := by
    rw [ho,← remove_one hf hz,← remove_one hF hz]
    change meromorphicOrderAt u z - 3 * meromorphicOrderAt v z ≠ ⊤
    lift meromorphicOrderAt u z to ℤ using hu with i
    lift meromorphicOrderAt v z to ℤ using hv with j
    exact (show (↑(i-3*j) : WithTop ℤ) ≠ ⊤ from WithTop.coe_ne_top)
  have iff : meromorphicOrderAt Q z = 0 ↔
      meromorphicOrderAt f z = 3 * meromorphicOrderAt F z := by
    rw [ho,← remove_one hf hz,← remove_one hF hz]
    change meromorphicOrderAt u z - 3 * meromorphicOrderAt v z = 0 ↔
      meromorphicOrderAt u z = 3 * meromorphicOrderAt v z
    lift meromorphicOrderAt u z to ℤ using hu with i
    lift meromorphicOrderAt v z to ℤ using hv with j
    change ((↑(i-3*j) : WithTop ℤ) = ↑(0:ℤ)) ↔ ((i:WithTop ℤ) = ↑(3*j))
    rw [WithTop.coe_inj,WithTop.coe_inj,sub_eq_zero]
  rw [← iff,meromorphicOrderAt_congr eq,meromorphicOrderAt_mul (f := fun _ : ℂ => (1/2:ℂ)) analyticAt_const.meromorphicAt hr,
    meromorphicOrderAt_const,ite_eq_right (by norm_num),zero_add]
  constructor
  · intro h
    by_contra bad
    rw [meromorphicOrderAt_logDeriv_eq_neg_one bad hn] at h
    have impossible : (0:ℤ) ≤ -1 := WithTop.coe_le_coe.mp (show ((0:ℤ):WithTop ℤ) ≤ ↑(-1:ℤ) from h)
    norm_num at impossible
  · exact meromorphicOrderAt_logDeriv_nonneg hm

theorem no_pole_iff (hf : IsContinuation L23 f) (hF : IsContinuation K23 F) :
    noPole f F β ↔ orderMatch f F β := by
  constructor
  · exact fun h z a b => (joint_order hf hF (by rintro rfl; simp at b)).mp (h z a b)
  · exact fun h z a b => (joint_order hf hF (by rintro rfl; simp at b)).mpr (h z a b)

end PrimeOrb.Continuous
end
#print axioms PrimeOrb.Continuous.joint_order
#print axioms PrimeOrb.Continuous.no_pole_iff

/- §34.1, height exactly k. The analytic truncation below is a hypothesis.
No loss on the exponent is taken in the summation or in the transfer. -/
noncomputable section
namespace PrimeOrb.Continuous.Majorant
open Real Filter Finset FieldTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5400
local notation "L23" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
variable {f F : ℂ → ℂ}

theorem strip_of_test (hf : IsContinuation L23 f) (hF : IsContinuation F23 F)
    {q : ℕ} (hq : 1 < q) (ht : ∀ J : ℕ, 100000 ≤ J → test q J (original J)) :
    noPole f F (1/2) :=
  (no_pole_iff hf hF).mpr (match_of_cofinal hf hF
    (cofinal_of_receiver (all_exponents_iff.mp ⟨q,hq,ht⟩)))

theorem strip_of_plus (hf : IsContinuation L23 f) (hF : IsContinuation F23 F)
    {q : ℕ} (hq : 1 < q) (ht : Plus q) : noPole f F (1/2) :=
  strip_of_test hf hF hq fun J _ => test_of_plus ht J

theorem strip_of_series (hf : IsContinuation L23 f) (hF : IsContinuation F23 F)
    (h : SeriesBound) : noPole f F (1/2) :=
  strip_of_plus hf hF (by decide : 1 < (2:ℕ)) (plus_of_series h)

def residue (f F : ℂ → ℂ) (z : ℂ) : ℝ :=
  (((meromorphicOrderAt f z).untop₀ : ℤ) - 3*((meromorphicOrderAt F z).untop₀ : ℤ) : ℤ) / (2:ℝ)

theorem vanish (h : orderMatch f F (1/2)) {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1) :
    residue f F z = 0 := by
  unfold residue
  rw [h z hl hu,WithTop.untop₀_mul]
  norm_num

def contribution (f F : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ((residue f F z : ℂ) / z) * ((k:ℝ):ℂ) ^ z

theorem one_term (h : orderMatch f F (1/2)) {k : ℕ} (hk : 1 ≤ k)
    {z : ℂ} (hu : z.re < 1) :
    ‖contribution f F k z‖ ≤ |residue f F z| / ‖z‖ * √k := by
  by_cases hz : 1/2 < z.re
  · simp [contribution,vanish h hz hu]
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [contribution,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le k1),
    Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le k1 (not_lt.mp hz))
    (by positivity)

def block (z : ℂ) : ℕ := ⌊|z.im|⌋₊ + 1

theorem harmonic (k : ℕ) : ∑ n ∈ Icc 1 k, (n:ℝ)⁻¹ ≤ 1+log k := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    harmonic_le_one_add_log k

/-- Unit-height estimates suffice. The same constant is used for both signs of Im z. -/
theorem sum_over_blocks {k : ℕ} (hk : 1 ≤ k) (S : Finset ℂ)
    (hb : ∀ z ∈ S, |z.im| < k)
    {B : ℝ} (hB : 0 ≤ B)
    (localBound : ∀ n ∈ Icc 1 k,
      ∑ z ∈ S.filter (fun z => block z = n), |residue f F z| / ‖z‖ ≤
        B*(1+log k)*(n:ℝ)⁻¹) :
    ∑ z ∈ S, |residue f F z| / ‖z‖ ≤ B*(1+log k)^2 := by
  have h (z : ℂ) (hz : z ∈ S) : block z ∈ Icc 1 k := by
    have hz' := (Nat.floor_lt (abs_nonneg z.im)).mpr (hb z hz)
    exact mem_Icc.mpr ⟨Nat.succ_pos _,hz'⟩
  have hl := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  rw [← sum_fiberwise_of_maps_to h]
  apply le_trans (sum_le_sum localBound)
  rw [← mul_sum,pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (harmonic k) (by positivity)

def Truncated (f F : ℂ → ℂ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop, ∃ S : Finset ℂ,
    (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ |z.im| < k) ∧
    ‖(D coeff k : ℂ) - ∑ z ∈ S, contribution f F k z‖ ≤ A*(1+log k)^2

def UnitBound (f F : ℂ → ℂ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k → ∀ n ∈ Icc 1 k, ∀ S : Finset ℂ,
    (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ block z = n) →
    ∑ z ∈ S, |residue f F z| / ‖z‖ ≤ B*(1+log k)*(n:ℝ)⁻¹

theorem sharp_prefix (h : orderMatch f F (1/2)) (ht : Truncated f F) (hs : UnitBound f F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k : ℕ in atTop, |D coeff k| ≤ C * √k * (1+log k)^2 := by
  obtain ⟨A,ha,ht⟩ := ht
  obtain ⟨B,hb,hs⟩ := hs
  refine ⟨1+A+B,by linarith,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with k hx hk
  obtain ⟨S,hS,hx⟩ := hx
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have sk : 1 ≤ √(k:ℝ) := by simpa using sqrt_le_sqrt k1
  have sb := sum_over_blocks (f := f) (F := F) hk S (fun z hz => (hS z hz).2.2) hb
    (fun n hn => hs k hk n hn _ (fun z hz => by
      obtain ⟨hm,he⟩ := mem_filter.mp hz
      exact ⟨(hS z hm).1,(hS z hm).2.1,he⟩))
  have whole : ‖∑ z ∈ S, contribution f F k z‖ ≤ B*(1+log k)^2 * √k := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun z hz => one_term h hk (hS z hz).2.1)).trans
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right sb (sqrt_nonneg _)
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  apply (norm_le_norm_sub_add _ (∑ z ∈ S, contribution f F k z)).trans
  apply (add_le_add hx whole).trans
  linarith only [mul_le_mul_of_nonneg_right sk (show 0 ≤ A*(1+log k)^2 by positivity),
    show 0 ≤ √(k:ℝ)*(1+log k)^2 by positivity]

theorem majorant_iff (hf : IsContinuation L23 f) (hF : IsContinuation F23 F)
    (ht : Truncated f F) (hs : UnitBound f F) :
    (noPole f F (1/2) ↔ PrefixBound) ∧ (PrefixBound ↔ SeriesBound) ∧
    (SeriesBound ↔ ∃ q : ℕ, 1 < q ∧ Plus q) := by
  have forward (h : noPole f F (1/2)) : PrefixBound := by
    obtain ⟨C,hC,he⟩ := sharp_prefix ((no_pole_iff hf hF).mp h) ht hs
    exact prefix_of_sharp hC he
  have back : (∃ q : ℕ, 1 < q ∧ Plus q) → noPole f F (1/2) := by
    rintro ⟨q,hq,h⟩
    exact strip_of_plus hf hF hq h
  exact ⟨⟨forward,fun h => strip_of_series hf hF (series h)⟩,
    ⟨series,fun h => forward (strip_of_series hf hF h)⟩,
    ⟨majorant,fun h => series (forward (back h))⟩⟩

#print axioms strip_of_test
#print axioms strip_of_plus
#print axioms strip_of_series
#print axioms vanish
#print axioms one_term
#print axioms harmonic
#print axioms sum_over_blocks
#print axioms sharp_prefix
#print axioms majorant_iff
end PrimeOrb.Continuous.Majorant
