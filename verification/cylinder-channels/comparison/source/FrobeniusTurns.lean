import FrobeniusConjugacy
import RelativeTwoTurns

/-!
# The two nonidentity turns have identical Frobenius weights

The field has degree 24 and its derived group has order 3. If the derived
group were central, every commutator would have order dividing both 3 and
8. Thus conjugation acts nontrivially on the two nonidentity elements.
One conjugator interchanges them at every prime and every scale.
-/

namespace FieldTarget.PrimePairs.FrobeniusTurns

open MinimalCompositum RelativeSelector FrobeniusConjugacy
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped commutatorElement

local notation "frobMass" => OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass

/-- A derived subgroup of order 3 in a group of order 24 cannot be central. -/
theorem noncentral_of_card {G : Type*} [Group G]
    (hG : Nat.card G = 24) (hD : Nat.card (commutator G) = 3) :
    ∃ u x : G, x ∈ commutator G ∧ ¬ Commute u x := by
  by_contra! hc
  have hi : (commutator G).index = 8 := by
    have h := (commutator G).card_mul_index
    rw [hG, hD] at h
    omega
  have hb : commutator G = ⊥ := by
    refine eq_bot_iff.mpr (Subgroup.commutator_le.mpr ?_)
    intro x _ y _
    have hm : ⁅x, y⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    have h₃ := orderOf_dvd_natCard (⟨⁅x,y⁆, hm⟩ : commutator G)
    rw [Subgroup.orderOf_mk, hD] at h₃
    have hx := (commutator G).pow_index_mem x
    rw [hi] at hx
    have h₈ : ⁅x,y⁆ ^ 8 = 1 := by
      rw [(hc x _ hm).commutatorElement_pow_left, (hc y _ hx).symm.commutator_eq]
    have hd : orderOf ⁅x,y⁆ ∣ 1 := Nat.dvd_gcd h₃ (orderOf_dvd_of_pow_eq_one h₈)
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))
  rw [hb] at hD
  simp at hD

/-- One fixed field automorphism reverses both turns. -/
theorem common_conjugator :
    ∃ u : Gal(Upper/ℚ), ∀ g : Turn, u * g.val * u⁻¹ = g.val⁻¹ := by
  have hG : Nat.card Gal(Upper/ℚ) = 24 :=
    (IsGalois.card_aut_eq_finrank ℚ Upper).trans upper_finrank
  obtain ⟨u, x, hx, hux⟩ := noncentral_of_card hG turn_card_commutator
  have hx1 : x ≠ 1 := fun h => hux (h.symm ▸ Commute.one_right u)
  have hne : u * x * u⁻¹ ≠ 1 := by
    intro he
    exact hx1 (mul_left_cancel ((mul_inv_eq_iff_eq_mul.mp he).trans (by simp)) : x = 1)
  have hm : u * x * u⁻¹ ∈ commutator Gal(Upper/ℚ) :=
    Subgroup.Normal.conj_mem inferInstance x hx u
  let t : Turn := ⟨x, (fixes_lower_iff _).mpr hx, hx1⟩
  let t' : Turn := ⟨u * x * u⁻¹, (fixes_lower_iff _).mpr hm, hne⟩
  have he : u * x * u⁻¹ = x⁻¹ := (turn_cases t t').resolve_left
    (fun he => hux (mul_inv_eq_iff_eq_mul.mp he))
  refine ⟨u, fun g => ?_⟩
  rcases (show g.val = x ∨ g.val = x⁻¹ from turn_cases t g) with hg | hg
  · rw [hg, he]
  · rw [hg]
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv he

theorem conjugate_inverse {g : Gal(Upper/ℚ)} (hg : g ∈ commutator Gal(Upper/ℚ))
    (h1 : g ≠ 1) : ∃ u : Gal(Upper/ℚ), u * g * u⁻¹ = g⁻¹ := by
  obtain ⟨u, hu⟩ := common_conjugator
  exact ⟨u, hu ⟨g, (fixes_lower_iff _).mpr hg, h1⟩⟩

theorem turn_mass_inv (g : Turn) (p : Nat.Primes) :
    frobMass g.val⁻¹ p = frobMass g.val p := by
  obtain ⟨u, hu⟩ := common_conjugator
  rw [← hu g, mass_conj]

theorem turn_primeWeight_inv (g : Turn) :
    primeWeight g.val⁻¹ = primeWeight g.val := by
  obtain ⟨u, hu⟩ := common_conjugator
  rw [← hu g, primeWeight_conj]

theorem turn_excess_inv {q : ℕ} {P : ScaleParams} (s : Scale q P) (g : Turn) :
    s.Excess g.val⁻¹ ↔ s.Excess g.val := by
  obtain ⟨u, hu⟩ := common_conjugator
  rw [← hu g, excess_conj]

theorem turn_mass_eq (g h : Turn) (p : Nat.Primes) :
    frobMass h.val p = frobMass g.val p := by
  rcases turn_cases g h with he | he
  · rw [he]
  · rw [he, turn_mass_inv]

theorem turn_primeWeight_eq (g h : Turn) : primeWeight h.val = primeWeight g.val := by
  rcases turn_cases g h with he | he
  · rw [he]
  · rw [he, turn_primeWeight_inv]

theorem turn_excess_iff {q : ℕ} {P : ScaleParams} (s : Scale q P) (g h : Turn) :
    s.Excess h.val ↔ s.Excess g.val := by
  rcases turn_cases g h with he | he
  · rw [he]
  · rw [he, turn_excess_inv]

end FieldTarget.PrimePairs.FrobeniusTurns

#print axioms FieldTarget.PrimePairs.FrobeniusTurns.noncentral_of_card
#print axioms FieldTarget.PrimePairs.FrobeniusTurns.common_conjugator
#print axioms FieldTarget.PrimePairs.FrobeniusTurns.conjugate_inverse
#print axioms FieldTarget.PrimePairs.FrobeniusTurns.turn_mass_inv
#print axioms FieldTarget.PrimePairs.FrobeniusTurns.turn_primeWeight_inv
#print axioms FieldTarget.PrimePairs.FrobeniusTurns.turn_excess_inv
#print axioms FieldTarget.PrimePairs.FrobeniusTurns.turn_mass_eq
#print axioms FieldTarget.PrimePairs.FrobeniusTurns.turn_primeWeight_eq
#print axioms FieldTarget.PrimePairs.FrobeniusTurns.turn_excess_iff
