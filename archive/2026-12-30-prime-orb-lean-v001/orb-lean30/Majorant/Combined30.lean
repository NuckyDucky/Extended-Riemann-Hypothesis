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
import GaussianLogDerivativeDisk
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind
import DedekindMixedThetaTail
import DedekindMixedTheta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula
import DedekindGaloisSplitCells
import Discriminant23RamifiedPrime
import DedekindRationalLogDerivative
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
end
/- From OrbContinuous30.lean, extending the growth conclusion to the full open strip used by the proof. -/
/- Polynomial bounds and central values -/
/-!
The growth and center estimates from L37/revision-work/verification/cylinder-channels/comparison/source.
The six comparison modules are compiled together at their original definitions.
The FieldGrowth component retains center_lower and the right-edge argument from
right_nonzero, with the domain restricted to Re(s) ≥ 1. No individual zero
condition is required.
-/
/- FieldGrowth.lean at SHA-256 75a5ffb3bc55825d5fb40c1a87c1082bda0b8321b5082ec36cee4a826016dde9 -/
namespace FieldTarget.PrimePairs.FieldGrowth

open ArtinPrimitiveRootsConjecture Complex Metric Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Arith Artin.Dedekind
open scoped Topology
attribute [local instance] Thesis.assemblyStepLTheory

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

theorem nonzero_closed_right (hg : IsContinuation K g)
    {s : ℂ} (hs : 1 ≤ s.re) : g s ≠ 0 := by
  by_cases h : s = 1
  · exact h.symm ▸ hg.one_ne_zero
  have ho := Primes.hecke_residue (1 : CFT.Hecke K) hs
  rw [← hg.meromorphicZeta_eq_L] at ho
  have he : meromorphicOrderAt (meromorphicZeta g) s = 0 := by
    simpa [h, WithTop.untop₀_eq_zero, hg.order_ne_top] using ho
  intro hz
  exact (ne_of_gt (hg.order_pos_iff.mpr hz)) he

theorem center_lower (hg : IsContinuation K g) :
    ∃ b > 0, ∀ c : ℂ, c.re = 2 → b ≤ ‖g c‖ := by
  let M := ∑' I : Ideal (𝓞 K), ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K 2 I‖
  have hm := (weight_sum K (s := 2) (by norm_num)).summable.norm
  refine ⟨(Real.exp M)⁻¹, by positivity, fun c hc => ?_⟩
  have hc' : 1 < c.re := by linarith
  rw [hg.eqOn c hc', norm_mul]
  have h1 : 1 ≤ ‖c - 1‖ := by
    have h := re_le_norm (c - 1)
    rw [sub_re, hc, one_re] at h
    linarith
  refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) h1)
  have hp := (euler K hc').norm
  apply ge_of_tendsto hp
  refine Eventually.of_forall fun S => ?_
  simp only [norm_inv, Finset.prod_inv_distrib]
  have hn (v : FinPlace K) : 1 < v.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hn' (v : FinPlace K) : ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K c v.asIdeal‖ < 1 := by
    rw [OAI.NumberTheory.Transcendence.Artin.Dedekind.weight, norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (hn v)), neg_re, hc]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn v) (by norm_num)
  refine inv_anti₀ (by
    refine Finset.prod_pos fun v _ => norm_pos_iff.mpr (sub_ne_zero.mpr fun he => ?_)
    have hh := hn' v
    rw [← he, norm_one] at hh
    exact lt_irrefl _ hh) ?_
  let e : FinPlace K ↪ Ideal (𝓞 K) := ⟨fun v => v.asIdeal,
    fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h⟩
  have hsum := hm.sum_le_tsum (S.map e) (fun _ _ => norm_nonneg _)
  rw [Finset.sum_map] at hsum
  refine le_trans ?_ (Real.exp_le_exp.mpr hsum)
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  have hw : ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K c v.asIdeal‖ = ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K 2 (e v)‖ := by
    change ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K c v.asIdeal‖ = ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K 2 v.asIdeal‖
    simp only [OAI.NumberTheory.Transcendence.Artin.Dedekind.weight,
      norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (hn v)), neg_re, hc, re_ofNat]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, hw, add_comm]
  exact Real.add_one_le_exp _


end FieldTarget.PrimePairs.FieldGrowth
#print axioms FieldTarget.PrimePairs.FieldGrowth.nonzero_closed_right
#print axioms FieldTarget.PrimePairs.FieldGrowth.center_lower

/- ThetaStrip.lean at SHA-256 013b7b92d4804cbda42a571c2cce00b987d4457deec3f3677fd824266fa5963a -/
namespace FieldTarget.PrimePairs.ThetaStrip
open ArtinPrimitiveRootsConjecture Complex MeasureTheory Set
open DedekindZetaZeroFree.AbelianQuotient
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

/-- Recover the same completed mixed theta integral on either side of the strip.
This is the global off-pole form of the project's mixed theta continuation. -/
theorem uncomplete (hg : IsContinuation K g) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    meromorphicZeta g z = zetaGammaReciprocal K z * (Theta.mixedThetaPair K).Λ z := by
  let P : WeakFEPair ℂ := Theta.mixedThetaPair K
  have hk : P.k = 1 := Theta.mixedThetaPair_k K
  obtain ⟨u, hu, hqu⟩ :=
    entire_division_at_zero (zetaGammaReciprocal K)
      (zetaGammaReciprocal_differentiable K) (zetaGammaReciprocal_zero K)
  let Z : ℂ → ℂ := fun w => zetaGammaReciprocal K w * P.Λ₀ w - u w * P.f₀
    - zetaGammaReciprocal K w * (P.ε / (1 - w)) * P.g₀
  have hZ : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) ∧
      ∀ w : ℂ, w ≠ 0 → w ≠ 1 → Z w = zetaGammaReciprocal K w * P.Λ w :=
    weakFE_uncompletion P hk (zetaGammaReciprocal K) u
      (zetaGammaReciprocal_differentiable K) hu hqu
  have hD : IsDedekindZeta K Z := by
    refine ⟨hZ.1, ?_⟩
    intro w hw
    have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
    have hw1 : w ≠ 1 := by rintro rfl; norm_num at hw
    have hm : P.Λ w = zetaGammaFactor K w * NumberField.dedekindZeta K w :=
      (P.hasMellin (s := w) (by rwa [hk])).2.symm.trans
        (Theta.hasMellin_mixedThetaPair K hw).2
    rw [hZ.2 w hw0 hw1, hm, ← mul_assoc, zetaGammaReciprocal_mul_factor K w hw, one_mul]
  have hG : IsDedekindZeta K (meromorphicZeta g) :=
    ⟨fun _ hs => (hg.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hg.meromorphicZeta_eq hs⟩
  exact (continuation_eq_off_one hG hD h1).trans (hZ.2 z h0 h1)

end FieldTarget.PrimePairs.ThetaStrip
#print axioms FieldTarget.PrimePairs.ThetaStrip.uncomplete

/- GammaEdges.lean at SHA-256 ba8abae5e4e60afb5a6a51051b601f4f908bf0537d6da66e9f891f86de3bad3c -/
namespace FieldTarget
open DedekindZetaZeroFree.AbelianQuotient NumberField.InfinitePlace
open scoped ComplexConjugate
-- Euler integral and reflection estimates adapted from GaussianVaughanGammaStrip.
open Complex MeasureTheory Set

private theorem gamma_norm_le_real {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hx),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp

private theorem norm_sin_le_exp_abs_im (s : ℂ) :
    ‖Complex.sin s‖ ≤ Real.exp |s.im| := by
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, norm_ofNat]
  have h₁ : ‖Complex.exp (-s * I)‖ ≤ Real.exp |s.im| := by
    rw [Complex.norm_exp]
    simpa [mul_re] using Real.exp_le_exp.mpr (le_abs_self s.im)
  have h₂ : ‖Complex.exp (s * I)‖ ≤ Real.exp |s.im| := by
    rw [Complex.norm_exp]
    simpa [mul_re] using Real.exp_le_exp.mpr (neg_le_abs s.im)
  linarith [norm_sub_le (Complex.exp (-s * I)) (Complex.exp (s * I))]

/-- Reflected Gamma gives an exponential growth envelope for the reciprocal
across the strip used to control the entire uncompleted Gaussian factor. -/
private theorem inv_gamma_bound_on_strip :
    ∃ C > 0, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖(Complex.Gamma s)⁻¹‖ ≤ C * Real.exp (Real.pi * |s.im|) := by
  let B := max (Real.Gamma 2) (Real.Gamma 5)
  have hB : 0 < B := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2)).trans_le (le_max_left _ _)
  refine ⟨B / Real.pi, div_pos hB Real.pi_pos, fun s hs₁ hs₂ ht => ?_⟩
  let u := s - 3
  let g := Complex.Gamma (4 - s)
  let S := Complex.sin ((Real.pi : ℂ) * u)
  have him : s.im ≠ 0 := by intro h; rw [h, abs_zero] at ht; norm_num at ht
  have hnon (r : ℝ) : s - (r : ℂ) ≠ 0 := by
    intro h
    apply him
    simpa using congrArg Complex.im h
  have hγ : Complex.Gamma u ≠ 0 :=
    Complex.Gamma_ne_zero (fun n h => him (by simpa [u, sub_im] using congrArg Complex.im h))
  have hg : ‖g‖ ≤ B := by
    have hre : (4 - s).re = 4 - s.re := by simp [sub_re]
    apply (gamma_norm_le_real (by rw [hre]; linarith)).trans
    exact Real.convexOn_Gamma.le_max_of_mem_Icc (by norm_num) (by norm_num)
      ⟨by rw [hre]; linarith, by rw [hre]; linarith⟩
  have hgn : g ≠ 0 := Complex.Gamma_ne_zero fun n h => by
    have he := congrArg Complex.re h
    simp [sub_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hreflect : Complex.Gamma u * g = (Real.pi : ℂ) / S := by
    have hu : 1 - u = 4 - s := by dsimp [u]; ring
    simpa only [g, S, hu] using Complex.Gamma_mul_Gamma_one_sub u
  have hS : S ≠ 0 := by
    intro h
    rw [h, div_zero] at hreflect
    exact mul_ne_zero hγ hgn hreflect
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hinv : (Complex.Gamma u)⁻¹ = g * S / (Real.pi : ℂ) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_div_assoc, ← mul_assoc, hreflect, div_mul_cancel₀ _ hS, div_self hπ]
  have hSbd : ‖S‖ ≤ Real.exp (Real.pi * |s.im|) := by
    dsimp only [S]
    have he : |((Real.pi : ℂ) * u).im| = Real.pi * |s.im| := by
      simp [mul_im, u, sub_im, abs_mul, abs_of_pos Real.pi_pos]
    simpa only [he] using norm_sin_le_exp_abs_im ((Real.pi : ℂ) * u)
  have huBd : ‖(Complex.Gamma u)⁻¹‖ ≤ B / Real.pi * Real.exp (Real.pi * |s.im|) := by
    rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc
      _ ≤ B * Real.exp (Real.pi * |s.im|) / Real.pi :=
        div_le_div_of_nonneg_right (mul_le_mul hg hSbd (norm_nonneg S) hB.le) Real.pi_pos.le
      _ = _ := by ring
  have hstep (r : ℝ) : Complex.Gamma (s - (r : ℂ) + 1) =
      (s - (r : ℂ)) * Complex.Gamma (s - (r : ℂ)) :=
    Complex.Gamma_add_one _ (hnon r)
  have h₁ : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa using hstep 1
  have h₂ : Complex.Gamma (s - 1) = (s - 2) * Complex.Gamma (s - 2) := by
    simpa only [Complex.ofReal_ofNat, show s - 2 + 1 = s - 1 by ring] using hstep 2
  have h₃ : Complex.Gamma (s - 2) = (s - 3) * Complex.Gamma u := by
    simpa only [Complex.ofReal_ofNat, show s - 3 + 1 = s - 2 by ring, u] using hstep 3
  have hlow (r : ℝ) : 1 ≤ ‖s - (r : ℂ)‖ := ht.trans (by
    simpa only [sub_im, ofReal_im, sub_zero] using Complex.abs_im_le_norm (s - (r : ℂ)))
  rw [h₁, h₂, h₃]
  simp only [mul_inv, norm_mul]
  refine le_trans ?_ huBd
  have h₁' : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using hlow 1)
  have h₂' : ‖(s - 2)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using hlow 2)
  have h₃' : ‖(s - 3)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa using hlow 3)
  calc
    _ ≤ 1 * (1 * (1 * ‖(Complex.Gamma u)⁻¹‖)) := by gcongr
    _ = _ := by simp
variable (K : Type) [Field K] [NumberField K]

private theorem discr_pow_norm (u : ℂ) :
    ‖(((|NumberField.discr K| : ℤ) : ℂ) ^ u)‖ =
      ((|NumberField.discr K| : ℤ) : ℝ) ^ u.re := by
  have h : (0 : ℝ) < ((|NumberField.discr K| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  simpa only [Complex.ofReal_intCast] using Complex.norm_cpow_eq_rpow_re_of_pos h u

private theorem step_norm (a w : ℂ) :
    ‖a * w / 2 / (Real.pi : ℂ)‖ ≤ ‖a‖ * ‖w‖ := by
  rw [norm_div, norm_div, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)).trans
    (div_le_self (by positivity) (by norm_num))

private theorem cancel_norm (a b : ℂ) (x : ℝ) (hx : 0 ≤ x)
    (h : ‖b‖ ≤ ‖a‖ * x) : ‖a⁻¹‖ * ‖b‖ ≤ x := by
  rw [norm_inv]
  by_cases ha : a = 0
  · simpa [ha] using hx
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖a‖⁻¹)).trans_eq
    (inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ha) _)

theorem gamma_ratio_left_edge :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ z : ℂ, z.re = -1 / 2 →
      ‖zetaGammaReciprocal K z * dedekindGammaFactor K (1 - z)‖ ≤ A * ‖z + 2‖ ^ d := by
  let D : ℝ := (|NumberField.discr K| : ℤ)
  have hD : 0 < D := by
    unfold D
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  refine ⟨D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ), by positivity,
    nrRealPlaces K + 2 * nrComplexPlaces K, fun z hz => ?_⟩
  have h0 : z ≠ 0 := by intro h; simp [h] at hz; norm_num at hz
  have h1 : z + 1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [hz] at he
  have he : 1 - z = conj (z + 2) := by apply Complex.ext <;> norm_num [hz]
  have ha : ‖z‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num [hz]
  have hb : ‖z + 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num [hz]
  have hr : ‖(Gammaℝ z)⁻¹‖ * ‖Gammaℝ (1 - z)‖ ≤ ‖z + 2‖ := by
    apply cancel_norm _ _ _ (norm_nonneg _)
    rw [he, Gammaℝ_conj, norm_conj, Gammaℝ_add_two h0]
    exact (step_norm _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have hc : ‖(Gammaℂ z)⁻¹‖ * ‖Gammaℂ (1 - z)‖ ≤ ‖z + 2‖ ^ 2 := by
    apply cancel_norm _ _ _ (by positivity)
    rw [he, Gammaℂ_conj, norm_conj, show z + 2 = z + 1 + 1 by ring,
      Gammaℂ_add_one h1, Gammaℂ_add_one h0]
    refine (step_norm _ _).trans ?_
    rw [show z + 1 + 1 = z + 2 by ring, sq, ← mul_assoc]
    exact mul_le_mul ((step_norm _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
      hb (norm_nonneg _) (by positivity)
  simp only [zetaGammaReciprocal, dedekindGammaFactor, norm_mul, norm_pow, discr_pow_norm,
    show (-z / 2).re = 1 / 4 by rw [div_ofNat_re, neg_re, hz]; norm_num,
    show ((1 - z) / 2).re = 3 / 4 by rw [div_ofNat_re, sub_re, one_re, hz]; norm_num]
  rw [pow_add, pow_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hr (nrRealPlaces K))
      (pow_le_pow_left₀ (by positivity) hc (nrComplexPlaces K)) (by positivity) (by positivity))
    (by positivity))
  unfold D
  simp only [mul_pow]
  ac_rfl


theorem gamma_reciprocal_strip :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ,
      -1 / 2 ≤ z.re → z.re ≤ 3 / 2 → 2 ≤ |z.im| →
      ‖zetaGammaReciprocal K z‖ ≤ A * Real.exp (B * |z.im|) := by
  obtain ⟨C, hC, h⟩ := inv_gamma_bound_on_strip
  let D : ℝ := (|NumberField.discr K| : ℤ)
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast Int.add_one_le_of_lt (abs_pos.mpr (NumberField.discr_ne_zero K))
  have hp := (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
  let P := 2 * Real.pi
  have hP : 1 ≤ P := by unfold P; linarith
  have hP' : 0 < P := by linarith
  have hD' : 0 < D := by linarith
  refine ⟨D * (Real.pi * C) ^ nrRealPlaces K *
    (P ^ 2 * C) ^ nrComplexPlaces K, by positivity,
    ((nrRealPlaces K : ℝ) + nrComplexPlaces K) * Real.pi, by positivity,
    fun z hl hu ht => ?_⟩
  let E := Real.exp (Real.pi * |z.im|)
  have hd : ‖(((|NumberField.discr K| : ℤ) : ℂ) ^ (-z / 2))‖ ≤ D := by
    rw [discr_pow_norm]
    exact (Real.rpow_le_rpow_of_exponent_le hD
      (show (-z / 2).re ≤ 1 by rw [div_ofNat_re, neg_re]; linarith)).trans_eq (Real.rpow_one _)
  have hr : ‖(Gammaℝ z)⁻¹‖ ≤ Real.pi * C * E := by
    have he : |(z / 2).im| = |z.im| / 2 := by rw [div_ofNat_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hg := h (z / 2) (by rw [div_ofNat_re]; linarith) (by rw [div_ofNat_re]; linarith)
      (by rw [he]; linarith)
    have hg' : ‖(Gamma (z / 2))⁻¹‖ ≤ C * E := by
      apply hg.trans
      unfold E
      rw [he]
      gcongr
      linarith
    rw [Gammaℝ, mul_inv, norm_mul, ← cpow_neg, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      mul_assoc Real.pi C E]
    exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hp
      (show (-(-z / 2)).re ≤ 1 by rw [neg_re, div_ofNat_re, neg_re]; linarith)).trans_eq
      (Real.rpow_one _)) hg' (norm_nonneg _) Real.pi_pos.le
  have hc : ‖(Gammaℂ z)⁻¹‖ ≤ P ^ 2 * C * E := by
    have hg : ‖(Gamma z)⁻¹‖ ≤ C * E := h z (by linarith) (by linarith) (by linarith)
    rw [Gammaℂ, mul_inv, mul_inv, norm_mul, norm_mul, norm_inv, norm_ofNat,
      ← cpow_neg, neg_neg, show (2 : ℂ) * Real.pi = (P : ℂ) by simp [P],
      norm_cpow_eq_rpow_re_of_pos hP', mul_assoc (P ^ 2) C E]
    have hx : P ^ z.re ≤ P ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le hP (show z.re ≤ (2 : ℕ) by norm_num; linarith)).trans_eq
        (Real.rpow_natCast _ _)
    exact mul_le_mul ((mul_le_of_le_one_left (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)).trans hx)
      hg (norm_nonneg _) (by positivity)
  rw [zetaGammaReciprocal, norm_mul, norm_mul, norm_pow, norm_pow]
  refine le_trans (mul_le_mul (mul_le_mul hd
    (pow_le_pow_left₀ (norm_nonneg _) hr (nrRealPlaces K)) (by positivity) hD'.le)
    (pow_le_pow_left₀ (norm_nonneg _) hc (nrComplexPlaces K)) (by positivity) (by positivity)) ?_
  unfold E
  rw [mul_assoc _ Real.pi |z.im|, add_mul, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul]
  simp only [mul_pow]
  exact le_of_eq (by ring)

#print axioms FieldTarget.gamma_ratio_left_edge
#print axioms FieldTarget.gamma_reciprocal_strip
end FieldTarget

/- ThetaEdges.lean at SHA-256 6f6abeca04b569d4f7332bded91787591cf58c2fa1b564732fba1acb4d0368f2 -/
namespace FieldTarget.PrimePairs.ThetaEdges

open Complex NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Arith Artin.Dedekind
open DedekindZetaZeroFree.AbelianQuotient

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

private theorem zeta_bound (K : Type) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 3 / 2 ≤ z.re → ‖dedekindZeta K z‖ ≤ M := by
  have hm := (weight_sum K (s := 3 / 2) (by norm_num)).summable.norm
  refine ⟨∑' I : Ideal (𝓞 K), ‖OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K (3 / 2) I‖,
    tsum_nonneg (fun _ => norm_nonneg _), fun z hz => ?_⟩
  have hs := weight_sum K (s := z) (by linarith)
  rw [← hs.tsum_eq]
  apply (norm_tsum_le_tsum_norm hs.summable.norm).trans
  refine hs.summable.norm.tsum_le_tsum (fun I => ?_) hm
  by_cases h : I.absNorm = 0
  · have hn : -z ≠ 0 := neg_ne_zero.mpr (by rintro rfl; norm_num at hz)
    rw [OAI.NumberTheory.Transcendence.Artin.Dedekind.weight, h, Nat.cast_zero, zero_cpow hn, norm_zero]
    exact norm_nonneg _
  have hp := Nat.pos_of_ne_zero h
  rw [OAI.NumberTheory.Transcendence.Artin.Dedekind.weight, OAI.NumberTheory.Transcendence.Artin.Dedekind.weight, norm_natCast_cpow_of_pos hp, norm_natCast_cpow_of_pos hp, neg_re,
    neg_re, div_ofNat_re, re_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_of_lt hp)
    (neg_le_neg hz)

theorem right (hg : IsContinuation K g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 3 / 2 ≤ z.re → ‖g z‖ ≤ A * ‖z + 2‖ := by
  obtain ⟨M, hM, hζ⟩ := zeta_bound K
  refine ⟨M, hM, fun z hz => ?_⟩
  have hn : ‖z - 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num
    nlinarith
  rw [hg.eqOn z (by linarith), norm_mul, mul_comm]
  exact mul_le_mul (hζ z hz) hn (norm_nonneg _) hM

theorem left (hg : IsContinuation K g) :
    ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ ∀ z : ℂ, z.re = -1 / 2 →
      ‖g z‖ ≤ A * ‖z + 2‖ ^ d := by
  obtain ⟨A, hA, d, hratio⟩ := gamma_ratio_left_edge K
  obtain ⟨M, hM, hζ⟩ := zeta_bound K
  refine ⟨A * M, d + 1, by positivity, fun z hz => ?_⟩
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have h1 : z ≠ 1 := by rintro rfl; norm_num at hz
  have hr : 3 / 2 ≤ (1 - z).re := by norm_num [hz]
  have hr' : 1 < (1 - z).re := by linarith
  let P := Theta.mixedThetaPair K
  have hk : P.k = 1 := Theta.mixedThetaPair_k K
  have he : P.Λ z = P.Λ (1 - z) :=
    DedekindZetaZeroFree.Hecke.weakFEPair_selfDual_reflection P hk
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_selfDual K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_g₀_eq_f₀ K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K) z h0 h1
  have hm : P.Λ (1 - z) = dedekindGammaFactor K (1 - z) * dedekindZeta K (1 - z) :=
    (P.hasMellin (s := 1 - z) (by rwa [hk])).2.symm.trans
      (Theta.hasMellin_mixedThetaPair K hr').2
  have hu : meromorphicZeta g z = zetaGammaReciprocal K z * P.Λ z :=
    ThetaStrip.uncomplete hg h0 h1
  rw [he, hm, ← mul_assoc] at hu
  have hn : ‖z - 1‖ = ‖z + 2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num [hz]
  have hg' : g z = meromorphicZeta g z * (z - 1) := by
    rw [meromorphicZeta, div_mul_cancel₀ _ (sub_ne_zero.mpr h1)]
  rw [hg', hu, norm_mul, norm_mul, hn, pow_succ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (hratio z hz) (hζ _ hr)
    (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq (by ring)

end FieldTarget.PrimePairs.ThetaEdges

#print axioms FieldTarget.PrimePairs.ThetaEdges.right
#print axioms FieldTarget.PrimePairs.ThetaEdges.left

/- VerticalTransfer.lean at SHA-256 658e550292d5f3e5fafdf33e2254db8db53479a54f70d0c2d512470a0cc2aefb -/
namespace FieldTarget.PrimePairs

open Asymptotics Complex Filter Set
open scoped Topology

/-- Normalize by a power of the shifted coordinate and transfer the edge bounds
through the strip. The growth hypothesis only concerns the two unbounded ends. -/
theorem polynomial_of_edges {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (left : ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ ∀ z : ℂ, z.re = -1/2 → ‖g z‖ ≤ A * ‖z+2‖ ^ d)
    (right : ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 3/2 ≤ z.re → ‖g z‖ ≤ A * ‖z+2‖)
    (strip : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z : ℂ, -1/2 ≤ z.re → z.re ≤ 3/2 →
      2 ≤ |z.im| → ‖g z‖ ≤ A * Real.exp (B * |z.im|) * ‖z+2‖) :
    ∃ (A : ℝ) (n : ℕ), 0 < A ∧ ∀ z : ℂ, -1/2 < z.re → z.re < 9/2 →
      ‖g z‖ ≤ A * (1 + ‖z‖)^n := by
  obtain ⟨L, d, hL, hleft⟩ := left
  obtain ⟨R, hR, hright⟩ := right
  obtain ⟨A, B, hA, hB, hstrip⟩ := strip
  let C := L + R + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let f := fun z : ℂ => g z / (z + 2) ^ (d + 1)
  have hone (z : ℂ) (hz : -1/2 ≤ z.re) : 1 ≤ ‖z + 2‖ := by
    have h := Complex.re_le_norm (z + 2)
    norm_num [add_re] at h
    linarith
  have hpow (z : ℂ) (hz : -1/2 ≤ z.re) : ‖z + 2‖ ≤ ‖z + 2‖ ^ (d + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hone z hz))
  have hiff (z : ℂ) (hz : -1/2 ≤ z.re) (M : ℝ) :
      ‖f z‖ ≤ M ↔ ‖g z‖ ≤ M * ‖z + 2‖ ^ (d + 1) := by
    dsimp [f]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith [hone z hz]) _)]
  have hdiff : DiffContOnCl ℂ f (re ⁻¹' Ioo (-1/2 : ℝ) (3/2)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hclosure : closure (re ⁻¹' Ioo (-1/2 : ℝ) (3/2)) ⊆ re ⁻¹' Icc (-1/2 : ℝ) (3/2) :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)
    have hden : (z + 2 : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [hone z (hclosure hz).1])
    have hlin : DifferentiableAt ℂ (fun w : ℂ => w + 2) z := differentiableAt_id.add_const 2
    exact ((hg z).div (hlin.pow (d + 1)) (pow_ne_zero _ hden)).differentiableWithinAt
  have hgrowth : ∃ c < Real.pi / (3/2 - (-1/2 : ℝ)), ∃ D,
      f =O[comap (|·.im|) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-1/2 : ℝ) (3/2))]
        (fun z => Real.exp (D * Real.exp (c * |z.im|))) := by
    refine ⟨1 / 2, by linarith [Real.pi_gt_three], 2 * B, ?_⟩
    apply IsBigO.of_bound A
    have hLate : ∀ᶠ z : ℂ in comap (|·.im|) atTop, 2 ≤ |z.im| :=
      (eventually_ge_atTop (2 : ℝ)).comap _
    have hInside : ∀ᶠ z : ℂ in comap (|·.im|) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-1/2 : ℝ) (3/2)),
        z ∈ re ⁻¹' Ioo (-1/2 : ℝ) (3/2) :=
      eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hz)
    filter_upwards [hLate.filter_mono inf_le_left, hInside] with z ht hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hiff z hz.1.le]
    refine (hstrip z hz.1.le hz.2.le ht).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
        (hpow z hz.1.le) (norm_nonneg _) (by positivity))
    have hle : |z.im| ≤ 2 * Real.exp (1 / 2 * |z.im|) := by
      linarith [Real.add_one_le_exp (1 / 2 * |z.im|)]
    linarith [mul_le_mul_of_nonneg_left hle hB]
  have hLeft (z : ℂ) (hz : z.re = -1/2) : ‖f z‖ ≤ C := by
    rw [hiff z hz.ge, pow_succ]
    refine (hleft z hz).trans (mul_le_mul (by dsimp [C]; linarith) ?_ (by positivity) hC.le)
    exact le_mul_of_one_le_right (by positivity) (hone z hz.ge)
  have hRight (z : ℂ) (hz : 3/2 ≤ z.re) : ‖g z‖ ≤ C * ‖z + 2‖ ^ (d + 1) :=
    (hright z hz).trans (mul_le_mul (by dsimp [C]; linarith) (hpow z (by linarith))
      (norm_nonneg _) hC.le)
  have hedge (z : ℂ) (hz : z.re = 3/2) : ‖f z‖ ≤ C :=
    (hiff z (by linarith) C).mpr (hRight z hz.ge)
  refine ⟨C * 2 ^ (d + 1), d + 1, by positivity, fun z hz _ => ?_⟩
  have hlo : -1/2 ≤ z.re := by linarith
  have hmain : ‖g z‖ ≤ C * ‖z + 2‖ ^ (d + 1) := by
    rcases le_total z.re (3/2) with hi | hi
    · exact (hiff z hlo C).mp (PhragmenLindelof.vertical_strip hdiff hgrowth hLeft hedge hlo hi)
    · exact hRight z hi
  have hnorm : ‖z + 2‖ ≤ 2 * (1 + ‖z‖) := by
    refine (norm_add_le _ _).trans ?_
    norm_num
    linarith [norm_nonneg z]
  rw [mul_assoc, ← mul_pow]
  exact hmain.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) hC.le)

end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.polynomial_of_edges

/- FieldPolynomial.lean at SHA-256 b4a628534bb6b2df0e589ee8f55279db6c1c856ba2ecb31d3281f1ce69af7459 -/
namespace FieldTarget.PrimePairs.FieldPolynomial
open Complex MeasureTheory Set
open DedekindZetaZeroFree.AbelianQuotient
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable (K : Type) [Field K] [NumberField K]

/-- Both folded Mellin powers are bounded by t on the expanded strip.
One convergent real moment controls every height. -/
theorem bounded_regular :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖(Theta.mixedThetaPair K).Λ₀ z‖ ≤ A := by
  let P := Theta.mixedThetaPair K
  let q := fun t : ℝ => ‖(t : ℂ) ^ ((2 : ℂ) - 1) * (P.f t - P.f₀)‖
  have hq : IntegrableOn q (Ioi 1) :=
    (DedekindZetaZeroFree.Hecke.mellinSplitRemainder_f_integrable
      P (Theta.mixedThetaPair_k K) 2).norm
  refine ⟨∫ t in Ioi (1 : ℝ), 2 * q t,
    integral_nonneg (fun t => mul_nonneg (by norm_num) (norm_nonneg _)), fun z ha hb => ?_⟩
  rw [mixedTheta_mellin_eq_integral]
  apply norm_integral_le_of_norm_le (hq.const_mul 2)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := le_of_lt ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  change ‖((t : ℂ) ^ (z - 1) + (t : ℂ) ^ (-z)) * (P.f t - P.f₀)‖ ≤ 2 * q t
  dsimp only [q]
  rw [norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  simp only [norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, neg_re, re_ofNat]
  rw [two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
    (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))

/-- Away from both poles the two elementary fractions each cost at most the
norm of the constant term. -/
theorem bounded_completed :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      2 ≤ |z.im| → ‖(Theta.mixedThetaPair K).Λ z‖ ≤ A := by
  let P := Theta.mixedThetaPair K
  obtain ⟨A, hA, H⟩ := bounded_regular K
  refine ⟨A + ‖P.f₀‖ + ‖P.g₀‖, by positivity, fun z ha hb ht => ?_⟩
  have h0 : 1 ≤ ‖z‖ := by linarith [abs_im_le_norm z]
  have h1 : 1 ≤ ‖1 - z‖ := by
    have h := abs_im_le_norm (1 - z)
    rw [sub_im, one_im, zero_sub, abs_neg] at h
    linarith
  have hq {w c : ℂ} (hw : 1 ≤ ‖w‖) : ‖(1 / w) • c‖ ≤ ‖c‖ := by
    rw [norm_smul, norm_div, norm_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ hw (norm_nonneg _))
  change ‖P.Λ z‖ ≤ _
  rw [WeakFEPair.Λ, show P.k = 1 from Theta.mixedThetaPair_k K, ofReal_one,
    show P.ε = 1 from DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (H z ha hb) (hq h0))) (hq h1))

variable {K} {g : ℂ → ℂ}

/-- Polynomial vertical growth of the pole-removed function. No zero
hypothesis is used. -/
theorem growth (hg : IsContinuation K g) :
    ∃ (A : ℝ) (n : ℕ), 0 < A ∧ ∀ z : ℂ, -1/2 < z.re → z.re < 9/2 →
      ‖g z‖ ≤ A * (1 + ‖z‖)^n := by
  apply polynomial_of_edges hg.entire (ThetaEdges.left hg) (ThetaEdges.right hg)
  obtain ⟨C,hC,H⟩ := bounded_completed K
  obtain ⟨A,hA,B,hB,F⟩ := gamma_reciprocal_strip K
  refine ⟨A * C, B, by positivity, hB, fun z ha hb ht => ?_⟩
  have h0 : z ≠ 0 := by rintro rfl; norm_num at ht
  have h1 : z ≠ 1 := by rintro rfl; norm_num at ht
  have hden : ‖z - 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num
    nlinarith
  have he : g z = meromorphicZeta g z * (z - 1) := by
    rw [meromorphicZeta, div_mul_cancel₀ _ (sub_ne_zero.mpr h1)]
  rw [he, ThetaStrip.uncomplete hg h0 h1, norm_mul, norm_mul]
  apply mul_le_mul _ hden (norm_nonneg _) (by positivity)
  exact (mul_le_mul (F z ha hb ht) (H z ha hb ht) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

end FieldTarget.PrimePairs.FieldPolynomial
#print axioms FieldTarget.PrimePairs.FieldPolynomial.bounded_regular
#print axioms FieldTarget.PrimePairs.FieldPolynomial.bounded_completed
#print axioms FieldTarget.PrimePairs.FieldPolynomial.growth
noncomputable section
namespace PrimeOrb.Continuous.Majorant
open Real Metric MeromorphicOn Filter Finset FieldTarget.PrimePairs
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical Topology
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
variable {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}

def mass (f : ℂ → ℂ) (z : ℂ) : ℝ := ((meromorphicOrderAt f z).untop₀ : ℤ)

theorem mass_nonneg (hf : IsContinuation K f) (z : ℂ) : 0 ≤ mass f z := by
  have h : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.entire.analyticAt w
  have e := h.divisor_nonneg z
  rw [divisor_apply h.meromorphicOn (Set.mem_univ _)] at e
  unfold mass
  exact_mod_cast e

theorem jensen (hf : IsContinuation K f) {c : ℂ} {M : ℝ}
    (hc : f c ≠ 0) (hm : 1 ≤ M)
    (bound : ∀ z ∈ sphere c |(12/5:ℝ)|, ‖f z‖ ≤ M)
    (S : Finset ℂ) (hs : ∀ z ∈ S, dist z c ≤ (9/4:ℝ)) :
    ∑ z ∈ S, mass f z ≤ log (M/‖f c‖) / log ((12/5)/(9/4)) := by
  let T := closedBall c |(9/4:ℝ)|
  have h : AnalyticOnNhd ℂ f T := fun w _ => hf.entire.analyticAt w
  have g : AnalyticOnNhd ℂ f (closedBall c |(12/5:ℝ)|) := fun w _ => hf.entire.analyticAt w
  have d := (divisor f T).finiteSupport (isCompact_closedBall ..)
  let U := S ∪ d.toFinset
  have sub : Function.support (divisor f T) ⊆ (↑U : Set ℂ) := by
    intro z hz
    exact mem_union_right _ (d.mem_toFinset.mpr hz)
  have b := AnalyticOnNhd.sum_divisor_le (r := 9/4) (by norm_num) (by norm_num) hm g hc bound
  rw [finsum_eq_sum_of_support_subset _ sub,Int.cast_sum] at b
  apply le_trans _ b
  have e : ∑ z ∈ S, mass f z = ∑ z ∈ S, (divisor f T z : ℝ) := by
    refine sum_congr rfl fun z hz => ?_
    rw [divisor_apply h.meromorphicOn (show z ∈ T by
        simpa only [T,mem_closedBall,abs_of_pos (show (0:ℝ)<9/4 by norm_num)] using hs z hz)]
    rfl
  rw [e]
  apply sum_le_sum_of_subset_of_nonneg (subset_union_left ..)
  intro z _ _
  exact_mod_cast h.divisor_nonneg z

theorem close_center {t : ℝ} {z : ℂ} (hl : 0 < z.re) (hu : z.re < 1)
    (hi : |z.im-t| ≤ 1) : dist z ⟨2,t⟩ ≤ (9/4:ℝ) := by
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  obtain ⟨a,b⟩ := abs_le.mp hi
  dsimp
  nlinarith

/-- Zero count with multiplicity on a full unit-height slab, including
low ordinates. The radial gap is absolute and independent of k. -/
theorem slab_count (hf : IsContinuation K f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, |t| ≤ k →
      ∀ S : Finset ℂ, (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ |z.im-t| ≤ 1) →
      ∑ z ∈ S, mass f z ≤ C*(1+log k) := by
  obtain ⟨A,n,ha,hg⟩ := FieldPolynomial.growth hf
  obtain ⟨b,hb,low⟩ := FieldGrowth.center_lower hf
  let B := (A+1)*7^n
  have B1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have B0 := zero_lt_one.trans_le B1
  let L := log ((12/5)/(9/4))
  have hL : 0 < L := log_pos (by norm_num)
  refine ⟨(|log B-log b|+n)/L,by positivity,?_⟩
  intro k hk t ht S hS
  let c : ℂ := ⟨2,t⟩
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 := zero_lt_one.trans_le k1
  have lb := low c rfl
  have nc := norm_pos_iff.mp (hb.trans_le lb)
  have up (z : ℂ) (hz : z ∈ sphere c |(12/5:ℝ)|) : ‖f z‖ ≤ B*(k:ℝ)^n := by
    have d : ‖z-c‖ = 12/5 := by simpa only [mem_sphere,dist_eq_norm,abs_of_pos (by norm_num : (0:ℝ)<12/5)] using hz
    have re := Complex.abs_re_le_norm (z-c)
    rw [Complex.sub_re,d] at re
    change |z.re-2| ≤ 12/5 at re
    obtain ⟨l,u⟩ := abs_le.mp re
    have nc' : ‖c‖ ≤ 2+|t| := by
      rw [show c = 2 + (t:ℂ)*Complex.I by apply Complex.ext <;> simp [c]]
      refine (norm_add_le _ _).trans ?_
      simp [Complex.norm_real,Real.norm_eq_abs]
    have r : 1+‖z‖ ≤ 7*k := by linarith [norm_le_norm_sub_add z c]
    apply (hg z (by linarith) (by linarith)).trans
    unfold B
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) r _) (by positivity)
      (by positivity)
  have m1 := one_le_mul_of_one_le_of_one_le B1 (one_le_pow₀ (n := n) k1)
  apply (jensen hf nc m1 up S (fun z hz =>
    close_center (hS z hz).1 (hS z hz).2.1 (hS z hz).2.2)).trans
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hL.le
  rw [log_div (by positivity) (norm_ne_zero_iff.mpr nc),log_mul B0.ne' (by positivity),log_pow]
  linarith [le_abs_self (log B-log b),log_le_log hb lb,
    mul_nonneg (abs_nonneg (log B-log b)) (log_nonneg k1),Nat.cast_nonneg (α := ℝ) n]

#print axioms mass_nonneg
#print axioms jensen
#print axioms close_center
#print axioms slab_count
end PrimeOrb.Continuous.Majorant

noncomputable section
namespace PrimeOrb.Continuous.Majorant
open Real Metric MeromorphicOn Filter Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical Topology
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}

/-- At bounded heights use only the finite support of the divisor in
the unit disk. This avoids a separate assertion that 0 is not a zero. -/
theorem inverse_bound (hf : IsContinuation K f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, mass f z ≠ 0 → ‖z‖⁻¹ ≤ C := by
  let U := closedBall (0:ℂ) 1
  have h : AnalyticOnNhd ℂ f U := fun w _ => hf.entire.analyticAt w
  have d := (divisor f U).finiteSupport (isCompact_closedBall ..)
  let B := ∑ z ∈ d.toFinset, ‖z‖⁻¹
  have hp : 0 ≤ B := sum_nonneg fun _ _ => by positivity
  refine ⟨1+B,by linarith,?_⟩
  intro z hz
  by_cases h1 : 1 ≤ ‖z‖
  · exact (inv_le_one_of_one_le₀ h1).trans (by linarith)
  have hu : z ∈ U := by simpa [U] using (le_of_not_ge h1)
  have hm : z ∈ d.toFinset := by
    rw [d.mem_toFinset,Function.mem_support,divisor_apply h.meromorphicOn hu]
    exact fun e => hz (by simp [mass,e])
  have hB : ‖z‖⁻¹ ≤ B := single_le_sum (f := fun w : ℂ => ‖w‖⁻¹)
    (fun _ _ => by positivity) hm
  linarith

def level (z : ℂ) := ⌊|z.im|⌋₊ + 1

theorem mass_level (hf : IsContinuation K f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ n ∈ Icc 1 k, ∀ S : Finset ℂ,
    (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ level z = n) →
    ∑ z ∈ S, mass f z ≤ C*(1+log k) := by
  obtain ⟨C,hc,count⟩ := slab_count hf
  refine ⟨2*C,by positivity,?_⟩
  intro k hk n hn S hs
  have hnk : (n:ℝ) ≤ k := Nat.cast_le.mpr (mem_Icc.mp hn).2
  have r (z : ℂ) (hz : z ∈ S) : |z.im| < n ∧ n ≤ |z.im|+1 := by
    rw [← (hs z hz).2.2,level,Nat.cast_add,Nat.cast_one]
    exact ⟨Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le (abs_nonneg _)) _⟩
  have top := count k hk (n:ℝ) (by simpa using hnk) (S.filter (fun z => 0 ≤ z.im))
    (fun z hz => by
      obtain ⟨a,b⟩ := mem_filter.mp hz
      obtain ⟨l,u⟩ := r z a
      rw [abs_of_nonneg b] at l u
      exact ⟨(hs z a).1,(hs z a).2.1,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
  have bot := count k hk (-(n:ℝ)) (by simpa using hnk) (S.filter (fun z => ¬0 ≤ z.im))
    (fun z hz => by
      obtain ⟨a,b⟩ := mem_filter.mp hz
      obtain ⟨l,u⟩ := r z a
      rw [abs_of_neg (lt_of_not_ge b)] at l u
      exact ⟨(hs z a).1,(hs z a).2.1,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
  have both := add_le_add top bot
  rw [sum_filter_add_sum_filter_not] at both
  linarith

theorem weighted_level (hf : IsContinuation K f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k → ∀ n ∈ Icc 1 k, ∀ S : Finset ℂ,
    (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ level z = n) →
    ∑ z ∈ S, mass f z / ‖z‖ ≤ B*(1+log k)*(n:ℝ)⁻¹ := by
  obtain ⟨C,hc,count⟩ := mass_level hf
  obtain ⟨B,hb,bound⟩ := inverse_bound hf
  refine ⟨C*(B+1),mul_nonneg hc (by linarith),?_⟩
  intro k hk n hn S hs
  have np : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
  rw [← div_eq_mul_inv,le_div_iff₀ np,sum_mul]
  calc
    _ ≤ ∑ z ∈ S, mass f z*(B+1) := by
      apply sum_le_sum
      intro z hz
      by_cases h0 : mass f z = 0
      · simp [h0]
      have zp : 0 < ‖z‖ := (hs z hz).1.trans_le (Complex.re_le_norm _)
      have bn : (n:ℝ) ≤ ‖z‖+1 := by
        rw [← (hs z hz).2.2,level,Nat.cast_add,Nat.cast_one]
        gcongr
        exact (Nat.floor_le (abs_nonneg _)).trans (Complex.abs_im_le_norm _)
      have g : (n:ℝ)/‖z‖ ≤ B+1 := by
        apply le_trans (div_le_div_of_nonneg_right bn zp.le)
        rw [add_div,div_self zp.ne',one_div]
        linarith [bound z h0]
      rw [div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left g (mass_nonneg hf z)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (count k hk n hn S hs)
        (show 0 ≤ B+1 by linarith)).trans_eq (by ring)

#print axioms inverse_bound
#print axioms mass_level
#print axioms weighted_level
end PrimeOrb.Continuous.Majorant

end
end
/- The combined series -/
/- The regular primes -/
/-!
The actual rational-prime-power coefficients for Lemma 25.1 away from 23.
The construction of the three prime ideals and the split tests in
unramified_mass follow discriminant23CubicRootCount_eq_split_indicators
in Discriminant23CubicRootTrace.lean. We retain every positive exponent
and work with the residue-degree masses before multiplying by log p.
-/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget Finset IsDedekindDomain NumberField
open SuperZetaResearch.Discriminant23SplitMass
open scoped NumberField
attribute [local instance 3000] instDecidableEqFin
open private inertiaDegIn_rat_eq sexticSplit_iff_inertiaDegIn from Discriminant23FactorialTwoCutoff
open private galois_unramified_prime_count from DedekindGaloisSplitCells
open private perm_cube_eq_one_iff_sign from S3QuadraticSign
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
set_option maxHeartbeats 2300000
set_option maxRecDepth 7300

theorem fixes_iff (σ : Gal(L23/ℚ)) :
    σ ∈ discriminant23QuadraticSubfield.fixingSubgroup ↔ σ^3 = 1 := by
  rw [← discriminant23_sign_eq_one_iff_fixes_quadratic,discriminant23PermutationSign]
  have h := perm_cube_eq_one_iff_sign (discriminant23GaloisPermutation σ)
  rw [← map_pow, ← map_one discriminant23GaloisPermutation,
    discriminant23GaloisPermutation.injective.eq_iff] at h
  exact (h.trans (by rw [Units.ext_iff]; rfl)).symm

theorem two_or_three (σ : Gal(L23/ℚ)) : σ^3 = 1 ∨ σ^2 = 1 := by
  have all : ∀ g : Equiv.Perm (Fin 3), g^3 = 1 ∨ g^2 = 1 := by decide +kernel
  have h := all (discriminant23GaloisPermutation σ)
  rw [← map_pow,← map_pow,← map_one discriminant23GaloisPermutation,
      discriminant23GaloisPermutation.injective.eq_iff,
      discriminant23GaloisPermutation.injective.eq_iff] at h
  exact h

open scoped Classical

theorem six_power (σ : Gal(L23/ℚ)) (k : ℕ) :
    (if σ^k = 1 then 6 else 0) +
      (if (σ ≠ 1 ∧ σ^3 = 1) ∧ ¬ 3 ∣ k then 6 else 0) =
      3 * (if (σ^k)^3 = 1 then 2 else 0) := by
  by_cases h : σ = 1
  · simp [h]
  by_cases hc : σ^3 = 1
  · have hd := orderOf_dvd_iff_pow_eq_one.mpr hc
    have ho : orderOf σ = 3 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left
        (fun e => h (orderOf_eq_one_iff.mp e))
    have cond : σ^k = 1 ↔ 3 ∣ k := by rw [← orderOf_dvd_iff_pow_eq_one,ho]
    have he : (σ^k)^3 = 1 := by rw [← pow_mul,mul_comm,pow_mul,hc,one_pow]
    by_cases h3 : 3 ∣ k <;> simp [he,cond,h,hc,h3]
  · have h2 := (two_or_three σ).resolve_left hc
    have he : (σ^k)^3 = σ^k := by
      rw [pow_succ,← pow_mul,mul_comm k,pow_mul,h2,one_pow,one_mul]
    by_cases e : σ^k = 1 <;> simp [he,hc,e]

theorem unramified_mass {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) (k : ℕ) :
    residueDegreeMass L23 p k + (if Sextic.tag23 p = 2 ∧ ¬ 3 ∣ k then 6 else 0) =
      3 * residueDegreeMass F23 p k := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let q := cutoffRationalPrime hp
  have hNorm : q.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
  let : q.asIdeal.IsMaximal := q.isMaximal
  obtain ⟨Q₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 ℚ) (S := 𝓞 F23) q.asIdeal
  let Q : HeightOneSpectrum (𝓞 F23) :=
    ⟨Q₀.val, Q₀.property.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot Q₀.property⟩
  let hQ : Q.asIdeal.LiesOver q.asIdeal := Q₀.property.2
  let : Q.asIdeal.LiesOver q.asIdeal := hQ
  let : Q.asIdeal.IsMaximal := Q.isMaximal
  obtain ⟨P₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 F23) (S := 𝓞 L23) Q.asIdeal
  let P : HeightOneSpectrum (𝓞 L23) :=
    ⟨P₀.val, P₀.property.1, Ideal.ne_bot_of_mem_primesOver Q.ne_bot P₀.property⟩
  let hP : P.asIdeal.LiesOver Q.asIdeal := P₀.property.2
  let : P.asIdeal.LiesOver Q.asIdeal := hP
  let hOver : P.asIdeal.LiesOver q.asIdeal := Ideal.LiesOver.trans _ Q.asIdeal _
  let : P.asIdeal.LiesOver q.asIdeal := hOver
  let σ := discriminant23RationalFrobenius P
  have hσ := discriminant23RationalFrobenius_isArith P
  have hDisc := discriminant23_not_dvd_discr hp h23
  have hOrder := orderOf_isArithFrobAt_eq_inertiaDeg q P hOver
    (discriminant23_galois_unramified_at_rat_prime q (hNorm.trans_ne h23) P hOver) σ hσ
  have hTop : σ = 1 ↔ rationalPrimeSplitsCompletely L23 p := by
    rw [sexticSplit_iff_inertiaDegIn hp hDisc.2, ← orderOf_eq_one_iff, hOrder]
    change _ ↔ q.asIdeal.inertiaDegIn (𝓞 L23) = 1
    rw [Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.asIdeal Gal(L23/ℚ)]
  have hBot : σ ∈ discriminant23QuadraticSubfield.fixingSubgroup ↔ rationalPrimeSplitsCompletely F23 p := by
    have hFix := discriminant23_frobenius_pow_fixes_quadratic_iff q (hNorm.trans_ne h23) Q P hQ hP σ hσ 1
    simp only [pow_one, Nat.dvd_one] at hFix
    let I : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hCount := galois_unramified_prime_count F23 hp hDisc.1
    have hf : I.inertiaDegIn (𝓞 F23) = Q.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq F23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal Q.asIdeal Gal(F23/ℚ)
    rw [hFix, ← hf]
    change I.inertiaDegIn (𝓞 F23) = 1 ↔ _
    change (I.primesOver (𝓞 F23)).ncard * I.inertiaDegIn (𝓞 F23) = Module.finrank ℚ F23 at hCount
    constructor
    · intro h
      exact (mul_one _).symm.trans (h ▸ hCount)
    · intro h
      change (I.primesOver (𝓞 F23)).ncard = Module.finrank ℚ F23 at h
      rw [h] at hCount
      exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (hCount.trans (mul_one _).symm)
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have top : I.inertiaDegIn (𝓞 L23) ∣ k ↔ σ ^ k = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one,hOrder]
    have f : I.inertiaDegIn (𝓞 L23) = P.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq L23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.asIdeal Gal(L23/ℚ)
    rw [f]
  have bot : I.inertiaDegIn (𝓞 F23) ∣ k ↔ (σ ^ k)^3 = 1 := by
    have f : I.inertiaDegIn (𝓞 F23) = Q.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq F23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal Q.asIdeal Gal(F23/ℚ)
    rw [f, ← fixes_iff]
    exact (discriminant23_frobenius_pow_fixes_quadratic_iff q (hNorm.trans_ne h23)
      Q P hQ hP σ hσ k).symm
  have tag : Sextic.tag23 p = 2 ↔ σ ≠ 1 ∧ σ^3 = 1 := by
    rw [← fixes_iff,hBot,Ne,hTop,Sextic.tag23]
    by_cases h : rationalPrimeSplitsCompletely L23 p
    · simp [h]
    by_cases g : rationalPrimeSplitsCompletely F23 p
    · simp [h,g]
    · simp [h,g]
  rw [residueDegreeMass_of_unramified_galois_prime L23 hp hDisc.2,
      residueDegreeMass_of_unramified_galois_prime F23 hp hDisc.1,
      discriminant23QuadraticSubfield_finrank,discriminant23_galois_field_finrank]
  dsimp only [I] at top bot
  simp only [tag,top,bot]
  exact six_power σ k

end PrimeOrb.Continuous
#print axioms PrimeOrb.Continuous.fixes_iff
#print axioms PrimeOrb.Continuous.two_or_three
#print axioms PrimeOrb.Continuous.six_power
#print axioms PrimeOrb.Continuous.unramified_mass

end

/- The prime 23. From the checked Ramified/Ramified.lean supplied for this proof. -/
/-! Masses over the integer ideal (23). The sextic argument adapts the
checked IdentityField.lean:125–196 from work/lean-night/proofs.
The quadratic calculation works directly over ℤ, avoiding a base change
from the earlier calculation over the integers of ℚ. -/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget SuperZetaResearch.Discriminant23SplitMass IsDedekindDomain
open NumberField Finset
open scoped NumberField Classical
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "W" => Discriminant23GaloisField
local notation "v23" => discriminant23RamifiedPrime
local notation "I23" => (Ideal.span {((23 : ℕ) : ℤ)})
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

private theorem over_23 : (v23).asIdeal.LiesOver I23 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  refine ⟨Ideal.IsMaximal.eq_of_le (inferInstance : (I23).IsMaximal)
    (Ideal.comap_ne_top _ (v23).isPrime.ne_top) ?_⟩
  rw [Ideal.span_singleton_le_iff_mem]
  change algebraMap ℤ (𝓞 F23) (23 : ℤ) ∈ (v23).asIdeal
  simpa only [map_ofNat, discriminant23_ramifiedPrime_absNorm, Nat.cast_ofNat] using
    Ideal.absNorm_mem (v23).asIdeal

private theorem lower_primes_23 : primesOverFinset I23 (𝓞 F23) = {(v23).asIdeal} := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  have hI : I23 ≠ ⊥ := by simp
  ext q
  rw [mem_primesOverFinset_iff hI, Finset.mem_singleton]
  constructor
  · rintro ⟨hq,ho⟩
    let : q.LiesOver I23 := ho
    have h23 : (23 : 𝓞 F23) ∈ q := by
      simpa only [map_ofNat] using (Ideal.mem_of_liesOver q I23 (23:ℤ)).mp
        (by exact Ideal.subset_span (Set.mem_singleton _))
    apply Eq.symm
    apply (v23).isMaximal.eq_of_le hq.ne_top
    rw [discriminant23_ramifiedPrime_asIdeal, Ideal.span_singleton_le_iff_mem]
    apply hq.mem_of_pow_mem 2
    rw [discriminant23_ramifiedGenerator_sq]
    exact q.neg_mem h23
  · rintro rfl
    exact ⟨(v23).isPrime, over_23⟩

theorem lower_23_mass (k : ℕ) :
    FieldTarget.residueDegreeMass (FieldTarget.discriminant23QuadraticSubfield : Type) 23 k = 1 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (v23).asIdeal.LiesOver I23 := over_23
  let : (v23).asIdeal.IsPrime := (v23).isPrime
  have hf : (v23).asIdeal.inertiaDeg ℤ = 1 := by
    apply Nat.pow_right_injective (by decide : 1 < 23)
    change 23 ^ (v23).asIdeal.inertiaDeg ℤ = (23:ℕ)^1
    rw [Ideal.pow_inertiaDeg 23 (v23).asIdeal, discriminant23_ramifiedPrime_absNorm, pow_one]
  unfold residueDegreeMass primesAtExponent
  rw [Finset.sum_filter, lower_primes_23, Finset.sum_singleton]
  simp [hf]

/-- The principal ideal above 23 has relative residue degree one. -/
private theorem relative_23 (P : HeightOneSpectrum (𝓞 W)) (ho : P.asIdeal.LiesOver (v23).asIdeal) :
    P.asIdeal.inertiaDeg (𝓞 F23) = 1 := by
  have h := discriminant23_pairedClassLogWeight_eq v23 P ho 1
  rw [discriminant23PairedClassLogWeight, discriminant23_classWeight_at_ramifiedPrime,
    discriminant23_classWeight_at_ramifiedPrime] at h
  by_contra hn
  norm_num [Nat.dvd_one,hn] at h

/-- Over 23, containing 23 and containing the ramified generator are equivalent. -/
private theorem primes_23 :
    primesOverFinset I23 (𝓞 W) = primesOverFinset (v23).asIdeal (𝓞 W) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  have hI : I23 ≠ ⊥ := by simp
  ext P
  rw [mem_primesOverFinset_iff hI, mem_primesOverFinset_iff (v23).ne_bot]
  constructor
  · rintro ⟨hP, ho⟩
    let : P.LiesOver I23 := ho
    have h23 : (23 : 𝓞 W) ∈ P := by
      simpa only [map_ofNat] using (Ideal.mem_of_liesOver P I23 (23:ℤ)).mp
        (by exact Ideal.subset_span (Set.mem_singleton _))
    refine ⟨hP, ⟨(v23).isMaximal.eq_of_le (Ideal.comap_ne_top _ hP.ne_top) ?_⟩⟩
    rw [discriminant23_ramifiedPrime_asIdeal, Ideal.span_singleton_le_iff_mem]
    change algebraMap (𝓞 F23) (𝓞 W) discriminant23RamifiedGenerator ∈ P
    apply hP.mem_of_pow_mem 2
    rw [← map_pow, discriminant23_ramifiedGenerator_sq, map_neg, map_ofNat]
    exact P.neg_mem h23
  · rintro ⟨hP, ho⟩
    let : P.LiesOver (v23).asIdeal := ho
    let : (v23).asIdeal.LiesOver I23 := over_23
    exact ⟨hP, Ideal.LiesOver.trans _ (v23).asIdeal _⟩

theorem upper_23_mass (k : ℕ) : residueDegreeMass W 23 k = 3 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  let : (v23).asIdeal.IsMaximal := (v23).isMaximal
  obtain ⟨P₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 F23) (S := 𝓞 W) (v23).asIdeal
  let P : HeightOneSpectrum (𝓞 W) :=
    ⟨P₀.val, P₀.property.1, Ideal.ne_bot_of_mem_primesOver (v23).ne_bot P₀.property⟩
  have card := discriminant23_relative_prime_count_mul_residue_degree v23 P P₀.property.2
  rw [relative_23 P P₀.property.2, mul_one] at card
  have hI : I23 ≠ ⊥ := by simp
  have one (Q : Ideal (𝓞 W)) (hQ : Q ∈ primesOverFinset I23 (𝓞 W)) :
      Q.inertiaDeg ℤ = 1 := by
    obtain ⟨hp,ho⟩ := (mem_primesOverFinset_iff hI (𝓞 W)).mp hQ
    let : Q.IsPrime := hp
    let : Q.LiesOver I23 := ho
    rw [primes_23] at hQ
    have hv := (mem_primesOverFinset_iff (v23).ne_bot (𝓞 W)).mp hQ
    let : Q.LiesOver (v23).asIdeal := hv.2
    let Z : HeightOneSpectrum (𝓞 W) := ⟨Q,hp,Ideal.ne_bot_of_mem_primesOver (v23).ne_bot hv⟩
    have hf : Q.inertiaDeg (𝓞 F23) = 1 := relative_23 Z hv.2
    have hn := Ideal.absNorm_pow_inertiaDeg (v23).asIdeal Q
    rw [discriminant23_ramifiedPrime_absNorm,hf] at hn
    exact Nat.pow_right_injective (by decide : 1 < 23) ((Ideal.pow_inertiaDeg 23 Q).trans hn.symm)
  unfold residueDegreeMass primesAtExponent
  rw [Finset.sum_filter]
  calc
    _ = ∑ _Q ∈ primesOverFinset I23 (𝓞 W), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro Q hQ
      simp only [one Q hQ, one_dvd, ite_true]
    _ = 3 := by rw [primes_23]; simpa using card

#print axioms lower_23_mass
#print axioms upper_23_mass
end PrimeOrb.Continuous
end
/- Combined series -/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget NumberField
open scoped Classical
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

/-- All rational primes, including 23. The exponents start at one. -/
theorem power_mass {p : ℕ} (hp : p.Prime) (k : ℕ) :
    residueDegreeMass L23 p k + (if p ≠ 23 ∧ Sextic.tag23 p = 2 ∧ ¬ 3 ∣ k then 6 else 0)
      = 3 * residueDegreeMass F23 p k := by
  by_cases h : p = 23
  · subst p
    simp [lower_23_mass,upper_23_mass]
  · have he := unramified_mass hp h k
    by_cases ht : Sextic.tag23 p = 2 ∧ ¬3 ∣ k
    · rw [ite_eq_left ⟨h,ht⟩]
      rw [ite_eq_left ht] at he
      exact he
    · rw [ite_eq_right (fun e => ht e.2)]
      rw [ite_eq_right ht] at he
      exact he

/-- The prescribed coefficients are the actual combined Mangoldt coefficients. -/
theorem coefficient_identity (n : ℕ) :
    coeff n = (3/2:ℝ)*numberFieldMangoldt F23 n - (1/2:ℝ)*numberFieldMangoldt L23 n := by
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
    rw [coeff_power hp hk,numberFieldMangoldt_primePower _ hp hk,
        numberFieldMangoldt_primePower _ hp hk,localValue]
    have e := power_mass hp k
    split_ifs at e ⊢ with hg
    · have eq : (residueDegreeMass L23 p k:ℝ)+6 = 3*(residueDegreeMass F23 p k:ℝ) := by
        exact_mod_cast e
      linear_combination (Real.log p/2) * eq
    · have eq : (residueDegreeMass L23 p k:ℝ)+0 = 3*(residueDegreeMass F23 p k:ℝ) := by
        exact_mod_cast e
      linear_combination (Real.log p/2) * eq
  · have no : ¬ ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ n = p^j := by
      rintro ⟨p,j,hp,hj,e⟩
      exact h ((isPrimePow_nat_iff n).mpr ⟨p,j,hp,hj,e.symm⟩)
    rw [coeff_off no,numberFieldMangoldt_off_primePowers _ h,
        numberFieldMangoldt_off_primePowers _ h]
    ring

#print axioms coefficient_identity
end PrimeOrb.Continuous
end
noncomputable section
namespace PrimeOrb.Continuous.Majorant
open Real Filter Finset FieldTarget NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical Topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
local notation "L23" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
variable {f F : ℂ → ℂ}

theorem unit_bound (hf : IsContinuation L23 f) (hF : IsContinuation F23 F) :
    UnitBound f F := by
  obtain ⟨A,ha,fa⟩ := weighted_level hf
  obtain ⟨B,hb,fb⟩ := weighted_level hF
  refine ⟨A+2*B,by positivity,?_⟩
  intro k hk n hn S hs
  have m (z : ℂ) : |residue f F z| ≤ mass f z + 2*mass F z := by
    have eq : residue f F z = (mass f z - 3*mass F z)/2 := by
      unfold residue mass
      push_cast
      ring
    rw [eq,abs_le]
    constructor <;> linarith [mass_nonneg hf z,mass_nonneg hF z]
  calc
    _ ≤ ∑ z ∈ S, (mass f z / ‖z‖ + 2 * (mass F z / ‖z‖)) := by
      refine sum_le_sum fun z _ => ?_
      exact (div_le_div_of_nonneg_right (m z) (norm_nonneg z)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      linarith only [fa k hk n hn S hs,fb k hk n hn S hs]

theorem sharp_of_truncation (hf : IsContinuation L23 f) (hF : IsContinuation F23 F)
    (ht : Truncated f F) (hp : noPole f F (1/2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k : ℕ in atTop, |D coeff k| ≤ C*√k*(1+log k)^2 :=
  sharp_prefix ((no_pole_iff hf hF).mp hp) ht (unit_bound hf hF)

theorem iff_of_truncation (hf : IsContinuation L23 f) (hF : IsContinuation F23 F)
    (ht : Truncated f F) :
    (noPole f F (1/2) ↔ PrefixBound) ∧ (PrefixBound ↔ SeriesBound) ∧
    (SeriesBound ↔ ∃ q : ℕ, 1 < q ∧ Plus q) :=
  majorant_iff hf hF ht (unit_bound hf hF)

/-- S is allowed to contain other points in the open strip. All added
regular points contribute exactly zero. -/
def valid (k : ℕ) (z : ℂ) := 0 < z.re ∧ z.re < 1 ∧ |z.im| < k

def atom (f : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ((mass f z : ℂ) / z) * ((k:ℝ):ℂ) ^ z

def FieldFormula (K : Type) [Field K] [NumberField K] (f : ℂ → ℂ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop, ∃ S : Finset ℂ,
    (∀ z ∈ S, valid k z) ∧ (∀ z, valid k z → mass f z ≠ 0 → z ∈ S) ∧
    ‖(D (numberFieldMangoldt K) k : ℂ) + ∑ z ∈ S, atom f k z‖ ≤ A*(1+log k)^2

theorem enlarge {k : ℕ} {S T : Finset ℂ} (sub : S ⊆ T)
    (good : ∀ z ∈ T, valid k z) (cover : ∀ z, valid k z → mass f z ≠ 0 → z ∈ S) :
    ∑ z ∈ S, atom f k z = ∑ z ∈ T, atom f k z := by
  apply sum_subset sub
  intro z hz out
  have m : mass f z = 0 := Classical.byContradiction fun h => out (cover z (good z hz) h)
  simp [atom,m]

theorem combine_D (k : ℕ) :
    D coeff k = 3/2*D (numberFieldMangoldt F23) k - 1/2*D (numberFieldMangoldt L23) k := by
  unfold D
  simp_rw [coefficient_identity]
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  ring

theorem combine_atom (k : ℕ) (z : ℂ) :
    contribution f F k z = (1/2:ℂ)*atom f k z - (3/2:ℂ)*atom F k z := by
  unfold contribution residue atom mass
  push_cast
  ring

theorem truncated_of_fields (hf : FieldFormula L23 f) (hF : FieldFormula F23 F) :
    Truncated f F := by
  obtain ⟨A,ha,ta⟩ := hf
  obtain ⟨B,hb,tb⟩ := hF
  refine ⟨A+2*B,by positivity,?_⟩
  filter_upwards [ta,tb] with k he hE
  obtain ⟨S,hs,cs,es⟩ := he
  obtain ⟨T,ht,ct,et⟩ := hE
  have good : ∀ z ∈ S ∪ T, valid k z := fun z hz =>
    (mem_union.mp hz).elim (hs z) (ht z)
  refine ⟨S ∪ T,good,?_⟩
  rw [enlarge (subset_union_left ..) good cs] at es
  rw [enlarge (subset_union_right ..) good ct] at et
  let x := (D (numberFieldMangoldt L23) k : ℂ) + ∑ z ∈ S ∪ T, atom f k z
  let y := (D (numberFieldMangoldt F23) k : ℂ) + ∑ z ∈ S ∪ T, atom F k z
  have eq : (D coeff k : ℂ) - ∑ z ∈ S ∪ T, contribution f F k z =
      (3/2:ℂ)*y - (1/2:ℂ)*x := by
    unfold x y
    simp_rw [combine_D,combine_atom]
    rw [sum_sub_distrib,← mul_sum,← mul_sum]
    push_cast
    ring
  rw [eq]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  norm_num
  change ‖x‖ ≤ _ at es
  change ‖y‖ ≤ _ at et
  linarith only [es,et,mul_nonneg ha (sq_nonneg (1+log k)),mul_nonneg hb (sq_nonneg (1+log k))]

theorem iff_of_fields (hf : IsContinuation L23 f) (hF : IsContinuation F23 F)
    (hx : FieldFormula L23 f) (hy : FieldFormula F23 F) :
    (noPole f F (1/2) ↔ PrefixBound) ∧ (PrefixBound ↔ SeriesBound) ∧
    (SeriesBound ↔ ∃ q : ℕ, 1 < q ∧ Plus q) :=
  iff_of_truncation hf hF (truncated_of_fields hx hy)

#print axioms unit_bound
#print axioms sharp_of_truncation
#print axioms iff_of_truncation
#print axioms enlarge
#print axioms combine_D
#print axioms combine_atom
#print axioms truncated_of_fields
#print axioms iff_of_fields
end PrimeOrb.Continuous.Majorant

