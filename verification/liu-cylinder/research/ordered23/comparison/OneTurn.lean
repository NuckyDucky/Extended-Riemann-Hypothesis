import QuietTurn
import FrobeniusConjugacy
/- Sextic analogue of the degree-24 argument in FrobeniusTurns.lean.
   We count the commutator subgroup and avoid choosing orientations. -/
noncomputable section
open Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Price23
open FieldTarget FieldTarget.PrimePairs AggregateReceiver HexWindow
open PrimeHorn SuperZetaResearch.Discriminant23SplitMass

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

theorem oneTurn : ∃ g : Gal(K/ℚ), derivedAverage K = primeWeight g := by
  have card : Nat.card (commutator Gal(K/ℚ)) = 3 := by
    rw [comm23, IsGalois.card_fixingSubgroup_eq_finrank]
    have t := Module.finrank_mul_finrank ℚ discriminant23QuadraticSubfield K
    rw [discriminant23QuadraticSubfield_finrank, discriminant23_galois_field_finrank] at t
    omega
  obtain ⟨u,x,hx,hn,h⟩ := pair
    ((IsGalois.card_aut_eq_finrank ℚ K).trans discriminant23_galois_field_finrank) card
  let a : S K := ⟨x,hx,hn⟩
  have same (b : S K) : primeWeight b.val = primeWeight x := by
    rcases h _ b.property.1 b.property.2 with ht|ht
    · rw [ht]
    rw [ht,FrobeniusConjugacy.primeWeight_conj]
  refine ⟨x,?_⟩
  let : Fintype (S K) := Fintype.ofFinite _
  let : Nonempty (S K) := ⟨a⟩
  have hc : (Fintype.card (S K) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext p
  change (Fintype.card (S K) : ℝ)⁻¹ * (∑ b : S K, primeWeight b.val p) = _
  simp only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,inv_mul_cancel_left₀ hc]

#print axioms oneTurn
end Price23
