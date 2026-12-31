import TurnMean
import Mathlib.NumberTheory.RamificationInertia.Galois
import DedekindGaloisSplitCells
import Discriminant23RamifiedPrime
import Discriminant23CubicRootTrace
import DedekindRationalLogDerivative
import OrbSextic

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

