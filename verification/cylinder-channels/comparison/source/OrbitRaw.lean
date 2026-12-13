import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess

/-!
# Unpacking the cylinder filter

The scale and band definitions are those of OpenAI math, Primes/Scale.lean
and Primes/Excess.lean, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.

The equivalence below uses no lower bound on J. It works for every
ScaleParams accepted by the imported scale type. The stock type imposes
100000 ≤ J and 0 < c. A port allowing every positive J can use the same
proof. For J = 0 one has m = 1, forcing H to be empty by its upper card
bound. A universal excess assertion on that empty band has no content.
-/

namespace FieldTarget.OrbitCap

open Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- The prime power condition alone admits cofinally many b, with u positive
when J is positive. This makes no assertion of regular band existence. -/
theorem cofinal_powers {q J : ℕ} (hq : 1 < q) (hJ : 0 < J) :
    ∃ᶠ b : ℕ in atTop, 2 ≤ b ∧ ∃ u : ℕ, 0 < u ∧ b ^ J = q ^ u := by
  rw [frequently_atTop]
  intro n
  obtain ⟨t, ht, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually
      ((eventually_ge_atTop n).and (eventually_ge_atTop 2)))).exists
  exact ⟨q ^ t, h₁, h₂, t * J, Nat.mul_pos ht hJ, (pow_mul ..).symm⟩

theorem zero_empty {b : ℕ} {c : ℝ} {H : Band} (h : RegularH b (b ^ 0) c H) :
    H.carrier = ∅ := by
  have hcard := h.card_le
  simp only [pow_zero, Nat.cast_one, Real.log_one, mul_zero] at hcard
  have hz : H.card = 0 := by exact_mod_cast le_antisymm hcard (Nat.cast_nonneg _)
  have he : H.intervals = ∅ := Finset.card_eq_zero.mp hz
  simp [Band.carrier, he]

/-- A single cutoff works for all powers, regular triples and directions.
The actual field degree and Frobenius prime weights appear directly. -/
def Raw (K : Type) [Field K] [NumberField K] (q : ℕ) (P : ScaleParams) : Prop :=
  ∀ᶠ b : ℕ in atTop, let m := b ^ P.J;
    ∀ u : ℕ, m = q ^ u → ∀ L core H : Band,
      RegularL b m q L core → RegularH b m P.c H →
      ∀ g : Gal(K/ℚ), ¬ BandExcess b m q H core (Module.finrank ℚ K) (primeWeight g)

theorem raw_iff (K : Type) [Field K] [NumberField K] (q : ℕ) (P : ScaleParams) :
    Raw K q P ↔ ∀ᶠ s in Scale.large q P, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  rw [Scale.large, eventually_comap]
  constructor
  · intro h
    filter_upwards [h] with b hb s hs g
    subst b
    have hL := s.regL
    have hH := s.regH
    rw [s.m_eq] at hL hH
    rw [Scale.Excess, s.m_eq]
    exact hb s.u (s.m_eq.symm.trans s.m_pow) s.L s.core s.H hL hH g⁻¹
  · intro h
    unfold Raw
    filter_upwards [eventually_ge_atTop 2, h] with b h₂ hb
    intro m u hu L core H hL hH g
    let s : Scale q P := ⟨b, m, u, h₂, rfl, hu, L, core, H, hL, hH⟩
    have hn := hb s rfl g⁻¹
    rw [Scale.Excess, inv_inv] at hn
    exact hn

end FieldTarget.OrbitCap

#print axioms FieldTarget.OrbitCap.cofinal_powers
#print axioms FieldTarget.OrbitCap.zero_empty
#print axioms FieldTarget.OrbitCap.raw_iff
