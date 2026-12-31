import TurnMean
import Mathlib.NumberTheory.RamificationInertia.Galois
import DedekindGaloisSplitCells
import Discriminant23RamifiedPrime
import Discriminant23CubicRootTrace
import DedekindRationalLogDerivative
import OrbSextic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module

/- Inertia31/Orbit23.lean -/
/-! Masses over the integer ideal (23). The sextic argument adapts the
checked IdentityField.lean:125–196 from work/lean-night/proofs.
The quadratic calculation works directly over ℤ, avoiding a base change
from the earlier calculation over the integers of ℚ. -/
noncomputable section
namespace PrimeOrb.Inertia31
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


open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
local notation "Γ" => Gal(W/ℚ)

theorem local_data (v : FinPlace W) (h : v.resPrime.val = 23) :
    v.f = 1 ∧ Nat.card (v.asIdeal.inertia Γ) = 2 := by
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

  have hO : v.asIdeal.LiesOver I23 := ⟨by rw [v.under_int,h]⟩
  let : v.asIdeal.LiesOver I23 := hO
  let : v.asIdeal.IsPrime := v.isPrime
  have hf := one v.asIdeal ((mem_primesOverFinset_iff hI _).mpr ⟨v.isPrime,hO⟩)
  refine ⟨hf,?_⟩
  have hh := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Γ) I23 v.asIdeal
  rw [← coe_primesOverFinset hI, Set.ncard_coe_finset, primes_23,card,hf,
    IsGalois.card_aut_eq_finrank,discriminant23_galois_field_finrank] at hh
  omega

theorem frob_inertia (v : FinPlace W) (h : v.resPrime.val = 23) (σ : Γ)
    (hs : ∀ x : 𝓞 W, σ • x - x ^ v.resPrime.val ∈ v.asIdeal) :
    σ ∈ v.asIdeal.inertia Γ := by
  rw [Ideal.mem_inertia]
  intro x
  have h1 := (pow_fixed_iff v).mpr (local_data v h).1 x
  simpa only [sub_sub_sub_cancel_right] using v.asIdeal.sub_mem (hs x) h1

#print axioms local_data
#print axioms frob_inertia

open Polynomial
open private cubic cubic_map cubic_monic cubic_separable cubic_integral_splits
  eq_one_of_fixes_integral_cubic_roots smul_mem_integral_cubic_roots from Discriminant23FactorialSplitMask

abbrev Roots23 := ↥(cubic (𝓞 W)).roots.toFinset
instance : MulAction Γ Roots23 where
  smul σ r := ⟨σ • r.val, Multiset.mem_toFinset.mpr
    (smul_mem_integral_cubic_roots σ (Multiset.mem_toFinset.mp r.property))⟩
  one_smul r := Subtype.ext (one_smul _ r.val)
  mul_smul σ τ r := Subtype.ext (mul_smul σ τ r.val)

theorem roots_card : Fintype.card Roots23 = 3 := by
  let mk := algebraMap (𝓞 W) W
  have hm := cubic_integral_splits.roots_map_of_ne_zero (φ := mk) (by
    rw [cubic_map]
    exact (cubic_monic W).ne_zero)
  rw [cubic_map] at hm
  have hn : ((cubic (𝓞 W)).roots.map mk).Nodup := hm ▸ nodup_roots (cubic_separable W (by norm_num))
  rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hn.of_map,
    ← cubic_integral_splits.natDegree_eq_card_roots]
  unfold cubic
  have h₁ : ((X : (𝓞 W)[X]) ^ 3 - X).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [h₁]), h₁]

#print axioms roots_card

abbrev inertia (v : FinPlace W) := v.asIdeal.inertia Γ
abbrev Orbits (v : FinPlace W) := MulAction.orbitRel.Quotient (inertia v) Roots23
def project (v : FinPlace W) (x : Roots23) : Orbits v :=
  Quotient.mk (MulAction.orbitRel (inertia v) Roots23) x

theorem orbit_count (v : FinPlace W) (h : v.resPrime.val = 23) :
    Nat.card (Orbits v) = 2 := by
  classical
  let := Fintype.ofFinite (Orbits v)
  have hi : Nat.card (inertia v) = 2 := (local_data v h).2
  have hr : Nat.card Roots23 = 3 := by rw [Nat.card_eq_fintype_card,roots_card]
  have hs : Function.Surjective (project v) := Quotient.mk_surjective
  have hn : ¬Function.Injective (project v) := by
    intro hin
    have htr (σ : inertia v) : σ = 1 := by
      apply Subtype.ext
      apply eq_one_of_fixes_integral_cubic_roots
      intro r hr'
      let x : Roots23 := ⟨r,Multiset.mem_toFinset.mpr hr'⟩
      have he : project v (σ • x) = project v x := Quotient.eq.mpr ⟨σ,rfl⟩
      exact congrArg Subtype.val (hin he)
    have hh : Subsingleton (inertia v) := ⟨fun x y => (htr x).trans (htr y).symm⟩
    let := Fintype.ofFinite (inertia v)
    have hl := Fintype.card_le_one_iff_subsingleton.mpr hh
    rw [← Nat.card_eq_fintype_card] at hl
    omega
  have hu := Fintype.card_lt_of_surjective_not_injective _ hs hn
  rw [roots_card,← Nat.card_eq_fintype_card] at hu
  suffices 1 < Nat.card (Orbits v) by omega
  by_contra! hsmall
  rw [Nat.card_eq_fintype_card] at hsmall
  have hh := Fintype.card_le_one_iff_subsingleton.mp hsmall
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by rw [roots_card]; decide : 0 < Fintype.card Roots23)
  have sur : Function.Surjective (fun g : inertia v => g • x) := by
    intro y
    have he : project v y = project v x := hh.elim _ _
    exact Quotient.eq.mp he
  have hc := Nat.card_le_card_of_surjective _ sur
  omega

open scoped Pointwise in
theorem decomposition (v : FinPlace W) (h : v.resPrime.val = 23) :
    inertia v = MulAction.stabilizer Γ v.asIdeal := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  let : v.asIdeal.LiesOver I23 := ⟨by rw [v.under_int,h]⟩
  let : v.asIdeal.IsPrime := v.isPrime
  have hf : v.asIdeal.inertiaDeg ℤ = 1 := (local_data v h).1
  apply Subgroup.eq_of_le_of_card_ge (Ideal.inertia_le_stabilizer (M := Γ) v.asIdeal)
  rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Γ) I23 v.asIdeal,hf,mul_one]

#print axioms decomposition
theorem canonical_inertia (v : FinPlace W) (h : v.resPrime.val = 23) :
    discriminant23RationalFrobenius v ∈ inertia v := by
  let q := cutoffRationalPrime (by decide : Nat.Prime 23)
  have ho : v.asIdeal.LiesOver q.asIdeal := by
    refine ⟨q.isMaximal.eq_of_le (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
    change Ideal.span {((23:ℕ) : 𝓞 ℚ)} ≤ _
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_natCast]
    exact (v.prime_mem_iff 23 (by decide)).mpr h
  apply frob_inertia v h
  intro x
  have ht := (discriminant23RationalFrobenius_isArith v) x
  rw [← ho.over,← Submodule.cardQuot_apply,← Ideal.absNorm_apply] at ht
  have hn : q.asIdeal.absNorm = 23 := cutoffRationalSpan_absNorm 23
  rw [hn] at ht
  rw [h]
  exact ht

theorem fixes (v : FinPlace W) (h : v.resPrime.val = 23) (k : ℕ) (x : Roots23) :
    project v ((discriminant23RationalFrobenius v ^ k) • x) = project v x :=
  Quotient.eq.mpr ⟨⟨_,(inertia v).pow_mem (canonical_inertia v h) k⟩,rfl⟩

def frobOrbit (v : FinPlace W) (h : v.resPrime.val = 23) (k : ℕ) : Orbits v → Orbits v :=
  Quotient.lift (fun x => project v ((discriminant23RationalFrobenius v ^ k) • x))
    (by
      intro x y hxy
      rw [fixes v h,fixes v h]
      exact Quotient.sound hxy)

theorem fixed_count (v : FinPlace W) (h : v.resPrime.val = 23) (k : ℕ) :
    Nat.card {a : Orbits v // frobOrbit v h k a = a} = 2 := by
  have he : ∀ a : Orbits v, frobOrbit v h k a = a := by
    intro a
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
    exact fixes v h k x
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv he)).trans (orbit_count v h)

theorem slot (v : FinPlace W) (h : v.resPrime.val = 23) :
    3 - Nat.card {a : Orbits v // frobOrbit v h 2 a = a} = 1 := by
  rw [fixed_count]


#print axioms orbit_count
#print axioms canonical_inertia
#print axioms fixes
#print axioms fixed_count
#print axioms slot

theorem realized : ∃ (v : FinPlace W) (h : v.resPrime.val = 23),
    Fintype.card Roots23 - Nat.card {a : Orbits v // frobOrbit v h 2 a = a} = 1 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨v,hv⟩ := pPlaces_nonempty W 23
  have h : v.resPrime.val = 23 := mem_pPlaces.mp hv
  refine ⟨v,h,?_⟩
  rw [roots_card,fixed_count]

#print axioms realized
end PrimeOrb.Inertia31
end

/- SignedPlane31/SignedPlane31.lean -/
section
attribute [local instance 3000] instDecidableEqFin Matrix.decidableEq
namespace PrimeOrb.SignedPlane31
open Matrix
abbrev G := Equiv.Perm (Fin 3)
abbrev M := Matrix (Fin 2) (Fin 2) ℤ
abbrev Q := Matrix (Fin 2) (Fin 2) ℚ
def plane (x y : ℤ) := ![x,y,-x-y]
def basisRow := !![(1:ℤ),0; 0,1; -1,-1]
def row (i : Fin 2) : Fin 3 := i.castSucc
def B (g : G) : M := Matrix.of fun i j => -basisRow (g.symm (row i)) j
def fixed (g : G) : ℤ := ∑ i, if g i = i then (1:ℤ) else 0
def μ (g : G) := 1 - fixed g
def turn (g : G) := 3 - fixed (g^2)

theorem plane_iff (z : Fin 3 → ℤ) :
    (∑ i, z i) = 0 ↔ z = plane (z 0) (z 1) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change z 0 + (z 1 + z 2) = 0 ↔ _
  constructor
  · intro h
    funext i
    fin_cases i <;> simp [plane]
    omega
  · intro h
    have hh := congrFun h 2
    simp [plane] at hh
    omega

theorem coefficients (i : Fin 3) (x y : ℤ) :
    basisRow i 0*x + basisRow i 1*y = plane x y i := by
  fin_cases i <;> simp [basisRow,plane]
  ring

theorem coordinates (g : G) (x y : ℤ) (i : Fin 2) :
    (B g *ᵥ ![x,y]) i = -plane x y (g.symm (row i)) := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,← coefficients]
  simp [B]
  ring

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem group_rule : ∀ g h : G, B (g*h) = -(B g * B h) := by decide +kernel
theorem joint : ∀ g : G, μ g = (B g).trace ∧ turn g = 2-((B g)^2).trace := by
  decide +kernel

theorem identity : B 1 = -1 := by decide +kernel

def J : M := !![1,1;-1,0]
theorem cycle : ∀ g : G, fixed g = 0 →
    (B g = J ∨ B g = 1-J) ∧ B g ^ 2 - B g + 1 = 0 ∧ B g ^ 3 = -1 ∧
    μ g = 1 ∧ turn g = 3 := by decide +kernel

theorem swap_table : ∀ x y : Fin 3, x ≠ y →
    let g := Equiv.swap x y
    (B g)^2 = 1 ∧ (B g).trace = 0 ∧ μ g = 0 ∧ turn g = 0 := by decide +kernel

theorem reflection (h : G) (hs : h.IsSwap) :
    (B h)^2 = 1 ∧ (B h).det = -1 ∧ μ h = 0 ∧ turn h = 0 := by
  obtain ⟨x,y,hxy,rfl⟩ := hs
  have hh := swap_table x y hxy
  refine ⟨hh.1,?_,hh.2.2⟩
  rw [Matrix.det_fin_two]
  clear hh
  revert hxy
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem J_cube : J^2 - J + 1 = 0 ∧ J^3 = -1 ∧ J^6 = 1 := by decide +kernel

def signedInertia (h : G) : Q :=
  (1/2:ℚ) • ((B h).map (fun z : ℤ => (z:ℚ)) - (1:Q))

theorem inertia_table : ∀ x y : Fin 3, x ≠ y →
    let A := signedInertia (Equiv.swap x y)
    A^2 = -A ∧ A.trace = -1 ∧ 2-(A^2).trace = 1 := by decide +kernel

theorem inertia (h : G) (hs : h.IsSwap) :
    let A := signedInertia h
    A^2 = -A ∧ A.trace = -1 ∧ 2-(A^2).trace = 1 := by
  obtain ⟨x,y,hxy,rfl⟩ := hs
  exact inertia_table x y hxy

def col (i : Fin 3) : Matrix (Fin 2) (Fin 1) ℚ :=
  ![!![-1; (1/2:ℚ)], !![(1/2:ℚ); -1], !![(1:ℚ); 1]] i

def cov (i : Fin 3) : Matrix (Fin 1) (Fin 2) ℚ :=
  ![!![(1:ℚ),0], !![(0:ℚ),1], !![(-1/2:ℚ),-1/2]] i

theorem factor : ∀ x y : Fin 3, x ≠ y → ∃ i : Fin 3,
    signedInertia (Equiv.swap x y) = col i * cov i ∧ (-cov i) * col i = 1 := by
  decide +kernel

theorem rank_one_inertia (h : G) (hs : h.IsSwap) : (signedInertia h).rank = 1 := by
  obtain ⟨x,y,hxy,rfl⟩ := hs
  obtain ⟨i,hi,he⟩ := factor x y hxy
  rw [hi]
  have hu := (rank_mul_le_left (col i) (cov i)).trans (rank_le_width (col i))
  have eq : (-cov i) * (col i * cov i) * (-col i) = 1 := by
    rw [← Matrix.mul_assoc,he,Matrix.one_mul,Matrix.mul_neg]
    rw [Matrix.neg_mul] at he
    exact he
  have hl := (rank_mul_le_left ((-cov i) * (col i * cov i)) (-col i)).trans
    (rank_mul_le_right (-cov i) (col i * cov i))
  rw [eq,Matrix.rank_one,Fintype.card_fin] at hl
  exact le_antisymm hu hl

theorem action (g : G) (x y : ℤ) :
    plane ((B g *ᵥ ![x,y]) 0) ((B g *ᵥ ![x,y]) 1) =
      fun i => -plane x y (g.symm i) := by
  let z : Fin 3 → ℤ := fun i => -plane x y (g.symm i)
  have h : ∑ i, z i = 0 := by
    unfold z
    rw [Finset.sum_neg_distrib,Equiv.sum_comp]
    simp [plane,Fin.sum_univ_succ]
  rw [coordinates,coordinates]
  exact ((plane_iff z).mp h).symm

theorem distinct (h : G) (hs : h.IsSwap) (g : G) :
    signedInertia h ≠ (B g).map (fun z : ℤ => (z:ℚ)) := by
  obtain ⟨x,y,hxy,rfl⟩ := hs
  exact (show ∀ x y : Fin 3, x ≠ y → ∀ g : G,
    signedInertia (Equiv.swap x y) ≠ (B g).map (fun z : ℤ => (z:ℚ)) by decide +kernel) x y hxy g

theorem inertia_projection (h : G) (hs : h.IsSwap) :
    (-signedInertia h)^2 = -signedInertia h ∧ (-signedInertia h).rank = 1 := by
  have hle (A : Q) : (-A).rank ≤ A.rank := by
    simpa using rank_mul_le_right (-1:Q) A
  have he : (-signedInertia h).rank = (signedInertia h).rank :=
    le_antisymm (hle _) (by simpa using hle (-signedInertia h))
  exact ⟨(neg_sq _).trans (inertia h hs).1,he.trans (rank_one_inertia h hs)⟩

theorem table : ∀ g : G, (μ g = -2 ∧ turn g = 0) ∨
    (μ g = 0 ∧ turn g = 0) ∨ (μ g = 1 ∧ turn g = 3) := by decide +kernel
#print axioms plane_iff
#print axioms coefficients
#print axioms coordinates
#print axioms group_rule
#print axioms joint
#print axioms identity
#print axioms cycle
#print axioms swap_table
#print axioms reflection
#print axioms J_cube
#print axioms inertia_table
#print axioms inertia
#print axioms factor
#print axioms rank_one_inertia
#print axioms action
#print axioms distinct
#print axioms inertia_projection
#print axioms table
end PrimeOrb.SignedPlane31
end

/- Projection31/Projection31.lean -/
section
attribute [local instance 3000] instDecidableEqFin Matrix.decidableEq
namespace PrimeOrb.Projection31
noncomputable section
abbrev G := Equiv.Perm (Fin 3)
abbrev M := Matrix (Fin 3) (Fin 3) ℝ

def P (g : G) : M := Matrix.of fun i j => if g j = i then 1 else 0
def S₀ : M := !![1,0,0; 0,0,1; 0,1,0]
def S₁ : M := !![0,0,1; 0,1,0; 1,0,0]
def S₂ : M := !![0,1,0; 1,0,0; 0,0,1]
def fro (A : M) := ∑ i, ∑ j, (A i j)^2
def energy (A : M) := fro (A*S₀-S₀*A) + fro (A*S₁-S₁*A) + fro (A*S₂-S₂*A)
def weight (A : M) := energy A / 6 + (3-fro A)/2
def mix (u : ℝ) (A : M) : M := (1-u) • (1:M) + u • A

theorem energy_mix (A : M) (u : ℝ) : energy (mix u A) = u^2 * energy A := by
  have h (S : M) : mix u A * S - S * mix u A = u • (A*S-S*A) := by
    rw [mix,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      one_mul,mul_one,add_sub_add_left_eq_sub,smul_sub]
  have f (B : M) : fro (u • B) = u^2 * fro B := by
    simp only [fro,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  rw [energy,h,h,h,f,f,f,energy,mul_add,mul_add]

theorem trace_mix (A : M) (u : ℝ) :
    (mix u A).trace = 3-u*(3-A.trace) := by
  simp [mix,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one]
  ring

theorem norm_mix (A : M) (u : ℝ) :
    fro (mix u A) = 3*(1-u)^2 + 2*u*(1-u)*A.trace + u^2*fro A := by
  simp [fro,mix,Fin.sum_univ_succ,Matrix.trace,Matrix.diag_apply,Matrix.one_apply]
  ring

theorem extend (A : M) (h : weight A = 3-A.trace) (u : ℝ) :
    weight (mix u A) = 3-(mix u A).trace := by
  unfold weight at *
  rw [energy_mix,trace_mix,norm_mix]
  linear_combination u^2 * h

set_option maxHeartbeats 1200000 in
theorem cases3 : ∀ g : G,
    (g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 2) ∨
    (g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 1) ∨
    (g 0 = 2 ∧ g 1 = 1 ∧ g 2 = 0) ∨
    (g 0 = 1 ∧ g 1 = 0 ∧ g 2 = 2) ∨
    (g 0 = 1 ∧ g 1 = 2 ∧ g 2 = 0) ∨
    (g 0 = 2 ∧ g 1 = 0 ∧ g 2 = 1) := by decide +kernel

theorem sum3 (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + (f 1 + f 2) := by
  simp [Fin.sum_univ_succ]

set_option maxHeartbeats 1600000 in
theorem permutation (g : G) :
    energy (P g) = 6*(3-(P g).trace) ∧ fro (P g) = 3 := by
  rcases cases3 g with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    simp only [energy,fro,Matrix.sub_apply,Matrix.mul_apply,sum3,Matrix.trace,Matrix.diag_apply] <;>
    norm_num [S₀,S₁,S₂,P,a,b,c]

theorem segment (g : G) (u : ℝ) :
    weight (mix u (P g)) = 3-(mix u (P g)).trace := by
  apply extend
  rw [weight,(permutation g).1,(permutation g).2]
  ring

theorem square (g : G) : weight (P (g^2)) = 3-(P (g^2)).trace := by
  rw [weight,(permutation _).1,(permutation _).2]
  ring

def projector (h : G) := (1/2:ℝ) • ((1:M)+P h)

theorem collision (h : G) (hh : (P h).trace = 1) :
    energy (projector h) = 3 ∧ fro (projector h) = 2 ∧ (projector h).trace = 2 ∧
    weight (projector h) = 1 ∧ weight (projector h) = 3-(projector h).trace := by
  have he : projector h = mix (1/2) (P h) := by
    rw [projector,mix,smul_add,show (1:ℝ)-1/2=1/2 by norm_num]
  rw [he,segment,energy_mix,trace_mix,norm_mix,(permutation h).1,(permutation h).2,hh]
  norm_num

theorem swap_trace (h : G) (hs : h.IsSwap) : (P h).trace = 1 := by
  obtain ⟨x,y,hxy,rfl⟩ := hs
  simp only [Matrix.trace,Matrix.diag_apply,sum3]
  fin_cases x <;> fin_cases y <;> norm_num [P,Equiv.swap_apply_def] at *

theorem inertia (h : G) (hs : h.IsSwap) :
    energy (projector h) = 3 ∧ fro (projector h) = 2 ∧ (projector h).trace = 2 ∧
    weight (projector h) = 1 ∧ weight (projector h) = 3-(projector h).trace :=
  collision h (swap_trace h hs)

theorem defect (A : M) (u : ℝ) :
    weight (mix u A) - (3-(mix u A).trace) = u^2 * (weight A - (3-A.trace)) := by
  unfold weight
  rw [energy_mix,trace_mix,norm_mix]
  ring

theorem matrices : P (Equiv.swap 1 2) = S₀ ∧ P (Equiv.swap 0 2) = S₁ ∧
    P (Equiv.swap 0 1) = S₂ := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [P,Equiv.swap_apply_def,S₀,S₁,S₂]

theorem square_projector (h : G) (hs : h.IsSwap) :
    (projector h).transpose = projector h ∧ projector h * projector h = projector h := by
  have ha : (P h).transpose = P h := by
    ext i j
    obtain ⟨x,y,_,rfl⟩ := hs
    simp only [P,Matrix.transpose_apply,Matrix.of_apply]
    have he : (Equiv.swap x y) i = j ↔ (Equiv.swap x y) j = i :=
      Equiv.swap_apply_eq_iff.trans eq_comm
    by_cases e : (Equiv.swap x y) i = j
    · rw [ite_eq_left e,ite_eq_left (he.mp e)]
    · rw [ite_eq_right e,ite_eq_right (mt he.mpr e)]
  have hb : P h * P h = 1 := by
    ext i j
    obtain ⟨x,y,_,rfl⟩ := hs
    simp [Matrix.mul_apply,P,Matrix.one_apply,eq_comm]
  constructor
  · simp [projector,ha]
  · rw [projector,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,mul_add,hb,
      one_mul,one_mul,mul_one]
    module

def flat : M := Matrix.of fun _ _ => 1/3
theorem flat_values : energy flat = 0 ∧ fro flat = 1 ∧ flat.trace = 1 ∧
    weight flat ≠ 3-flat.trace := by
  simp only [weight,energy,fro,Matrix.sub_apply,Matrix.mul_apply,sum3,Matrix.trace,Matrix.diag_apply]
  norm_num [flat,S₀,S₁,S₂]
#print axioms energy_mix
#print axioms trace_mix
#print axioms norm_mix
#print axioms extend
#print axioms cases3
#print axioms sum3
#print axioms permutation
#print axioms segment
#print axioms square
#print axioms collision
#print axioms swap_trace
#print axioms inertia
#print axioms defect
#print axioms matrices
#print axioms square_projector
#print axioms flat_values
end
end PrimeOrb.Projection31
end

/- Compare31/LocalAction.lean.in -/
noncomputable section
namespace PrimeOrb.LocalAction31
open PrimeOrb.Inertia31 NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private eq_one_of_fixes_integral_cubic_roots from Discriminant23FactorialSplitMask
open scoped NumberField
local notation "W" => Discriminant23GaloisField
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
attribute [local instance 3000] instDecidableEqFin

/-- Labelling the actual roots is arbitrary throughout. -/
def action {v : FinPlace W} (e : Roots23 ≃ Fin 3) (g : inertia v) : Equiv.Perm (Fin 3) where
  toFun i := e (g • e.symm i)
  invFun i := e (g⁻¹ • e.symm i)
  left_inv i := by simp
  right_inv i := by simp

theorem swap_three : ∀ p : Equiv.Perm (Fin 3), p ≠ 1 → p^2=1 →
    ∃ i j : Fin 3, i≠j ∧ p=Equiv.swap i j := by decide +kernel

theorem swap {v : FinPlace W} (hv : v.resPrime.val=23) (e : Roots23 ≃ Fin 3)
    (g : inertia v) (hg : g≠1) : (action e g).IsSwap := by
  have hn : action e g ≠ 1 := by
    intro he
    apply hg
    apply Subtype.ext
    apply eq_one_of_fixes_integral_cubic_roots
    intro r hr
    let x : Roots23 := ⟨r,Multiset.mem_toFinset.mpr hr⟩
    have ha : e (g • e.symm (e x)) = e x :=
      congrArg (fun f : Equiv.Perm (Fin 3) => f (e x)) he
    rw [e.symm_apply_apply] at ha
    exact congrArg Subtype.val (e.injective ha)
  have h2 : g^2=1 := by
    have h : Nat.card (inertia v)=2 := (local_data v hv).2
    rw [← h]
    exact pow_card_eq_one'
  have hp : action e g ^ 2=1 := by
    apply Equiv.ext
    intro i
    change e (g • e.symm (e (g • e.symm i))) = i
    rw [e.symm_apply_apply,← mul_smul,← pow_two,h2,one_smul,e.apply_symm_apply]
  obtain ⟨a,b,hab,h⟩ := swap_three _ hn hp
  exact ⟨a,b,hab,h⟩

theorem generators (v : FinPlace W) (hv : v.resPrime.val=23) :
    ∃! g : inertia v, g≠1 :=
  (Nat.card_eq_two_iff' 1).mp (local_data v hv).2

theorem readings {v : FinPlace W} (hv : v.resPrime.val=23)
    (e : Roots23 ≃ Fin 3) (g : inertia v) (hg : g≠1) :
    let h := action e g
    let A := SignedPlane31.signedInertia h
    let P := Projection31.projector h
    A.trace= -1 ∧ 2-(A^2).trace=1 ∧ (-A)^2= -A ∧ (-A).rank=1 ∧
    Projection31.energy P=3 ∧ Projection31.fro P=2 ∧ P.trace=2 ∧
    Projection31.weight P=1 := by
  have hs := swap hv e g hg
  have a := SignedPlane31.inertia _ hs
  have b := SignedPlane31.inertia_projection _ hs
  have c := Projection31.inertia _ hs
  exact ⟨a.2.1,a.2.2,b.1,b.2,c.1,c.2.1,c.2.2.1,c.2.2.2.1⟩

theorem actual : ∃ (v : FinPlace W) (_ : v.resPrime.val=23)
    (e : Roots23 ≃ Fin 3) (g : inertia v),
    (action e g).IsSwap ∧
    (SignedPlane31.signedInertia (action e g)).trace= -1 ∧
    2-((SignedPlane31.signedInertia (action e g))^2).trace=1 ∧
    Projection31.weight (Projection31.projector (action e g))=1 := by
  obtain ⟨v,hv,_⟩ := realized
  obtain ⟨g,hg,_⟩ := generators v hv
  let e := Fintype.equivFinOfCardEq roots_card
  have h := readings hv e g hg
  exact ⟨v,hv,e,g,swap hv e g hg,h.1,h.2.1,h.2.2.2.2.2.2.2⟩

#print axioms swap_three
#print axioms swap
#print axioms generators
#print axioms readings
#print axioms actual
end PrimeOrb.LocalAction31
end
