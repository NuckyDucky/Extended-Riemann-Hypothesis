import OrbSextic
import OrbMany
import OrbCells

/-! Use the pair lemma from ordered23/comparison/OneTurn.lean.
The restricted union costs just one class. The same painted cells
recover the complete signed compression, including its singular values. -/
noncomputable section
namespace PrimeOrb.Sextic
open FieldTarget FieldTarget.PrimePairs NumberField AggregateReceiver PrimeHorn
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes OrbArithmetic.Rungs OrbArithmetic.Common
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local notation "K" => Discriminant23GaloisField
open scoped commutatorElement
theorem pair {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 6)
    (hD : Nat.card (commutator G) = 3) :
    ∃ u x : G, x ∈ commutator G ∧ x ≠ 1 ∧
      ∀ y ∈ commutator G, y ≠ 1 → y = x ∨ y = u*x*u⁻¹ := by
  classical
  have nc : ∃ u x : G, x ∈ commutator G ∧ ¬ Commute u x := by
    by_contra! hc
    have hi : (commutator G).index = 2 := by
      have h := (commutator G).card_mul_index
      rw [hG,hD] at h
      omega
    have hb : commutator G = ⊥ := by
      refine eq_bot_iff.mpr (Subgroup.commutator_le.mpr ?_)
      intro x _ y _
      have hm : ⁅x,y⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      have h₃ := orderOf_dvd_natCard (⟨⁅x,y⁆,hm⟩ : commutator G)
      rw [Subgroup.orderOf_mk,hD] at h₃
      have hx := (commutator G).pow_index_mem x
      rw [hi] at hx
      have h₂ : ⁅x,y⁆ ^ 2 = 1 := by
        rw [(hc x _ hm).commutatorElement_pow_left,(hc y _ hx).symm.commutator_eq]
      have hd : orderOf ⁅x,y⁆ ∣ 1 := Nat.dvd_gcd h₃ (orderOf_dvd_of_pow_eq_one h₂)
      exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))
    rw [hb] at hD
    simp at hD
  obtain ⟨u,x,hx,hux⟩ := nc
  have hn : x ≠ 1 := fun h => hux (h.symm ▸ Commute.one_right u)
  have hne : u*x*u⁻¹ ≠ 1 := by
    intro he
    exact hn (mul_left_cancel ((mul_inv_eq_iff_eq_mul.mp he).trans (by simp)) : x = 1)
  have hd : u*x*u⁻¹ ≠ x := fun he => hux (mul_inv_eq_iff_eq_mul.mp he)
  let a : commutator G := ⟨x,hx⟩
  let b : commutator G := ⟨u*x*u⁻¹,Subgroup.Normal.conj_mem x hx u⟩
  have h1 : a ≠ 1 := fun h => hn (congrArg Subtype.val h)
  have h2 : b ≠ 1 := fun h => hne (congrArg Subtype.val h)
  have h3 : b ≠ a := fun h => hd (congrArg Subtype.val h)
  let := Fintype.ofFinite (commutator G)
  have full : ({b,a,1} : Finset (commutator G)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Nat.card_eq_fintype_card,hD]
    simp [h1,h2,h3]
  refine ⟨u,x,hx,hn,fun y hy hn' => ?_⟩
  have h : (⟨y,hy⟩ : commutator G) ∈ ({b,a,1} : Finset (commutator G)) :=
    full.symm ▸ Finset.mem_univ _
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h|h
  · exact Or.inr (congrArg Subtype.val h)
  · exact Or.inl (congrArg Subtype.val h)
  · exact (hn' (congrArg Subtype.val h)).elim

theorem one_class :
    OrbArithmetic.Common.count (fun g : S K => g.val) = 1 := by
  have card : Nat.card (commutator Gal(K/ℚ)) = 3 := by
    rw [comm23, IsGalois.card_fixingSubgroup_eq_finrank]
    have t := Module.finrank_mul_finrank ℚ discriminant23QuadraticSubfield K
    rw [discriminant23QuadraticSubfield_finrank, discriminant23_galois_field_finrank] at t
    omega
  obtain ⟨u,x,hx,hn,h⟩ := pair
    ((IsGalois.card_aut_eq_finrank ℚ K).trans discriminant23_galois_field_finrank) card
  have eq : imageOf (fun g : S K => g.val) = {ConjClasses.mk x} := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      change ConjClasses.mk a.val = ConjClasses.mk x
      rcases h _ a.property.1 a.property.2 with he|he
      · rw [he]
      apply Eq.symm
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u,he.symm⟩)
    · rintro (rfl : y = ConjClasses.mk x)
      exact ⟨⟨x,hx,hn⟩,rfl⟩
  rw [OrbArithmetic.Common.count,eq]
  simp

theorem one_cap {q : ℕ} {P : ScaleParams} {s : Scale q P} {F W : ℝ}
    (hq : 1 < q) (hw : 0 ≤ W) (cap : Actual K s F W) (fits : F ≤ s.b)
    (wide : W < s.H.logLength) :
    ¬ BandExcess s.b s.m q s.H s.core (Module.finrank ℚ K) (derivedAverage K) := by
  let : Fintype (S K) := Fintype.ofFinite _
  refine selected_average (fun g : S K => g.val) hq hw cap fits ?_
  simpa only [one_class,Nat.cast_one,mul_one] using wide

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]

open SuperZeta.CylinderWindowStability
theorem from_cylinder (P : PlaceChoices) (primes : Finset ℕ)
    (good : ∀ p ∈ primes, p.Prime ∧ p ≠ 23) (cells : ℕ → E →ₗ[ℂ] V)
    (N : ℕ) (depth : ∀ p ∈ primes, Real.log ((p:ℝ)+1) ≤ N * Real.log 2) :
    (∑ p ∈ primes, (Cylinder.read (score primes
      (fun p => signedPrimeCoefficient P p * Real.log p)) N p / Real.sqrt (p:ℝ)) • cells p).singularValues =
    (Window.first primes (fun p => ClassRows.std (tag23 p)) cells).singularValues := by
  rw [Cylinder.compression (fun p hp => (good p hp).1.pos) _ _ N depth]
  exact displayed P primes good cells

#print axioms pair
#print axioms one_class
#print axioms one_cap
#print axioms from_cylinder
end PrimeOrb.Sextic
