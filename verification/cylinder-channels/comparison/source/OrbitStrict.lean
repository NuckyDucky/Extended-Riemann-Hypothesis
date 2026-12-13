import OrbitCapacity
import OrbitLog

/-!
# Strict dilation capacity

At either threshold the integer number of intervals is forced to be
c J log b. Squaring would give an integer multiple of (log b)^2 equal
to an integer. The log-square obstruction rules out each equality even
at a single base.
-/
namespace FieldTarget.OrbitStrict
open Real Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {b J : ℕ} {c : ℝ} {H : Band}

theorem strict (hb : 2 ≤ b) (hJ : 0 < J) (hc : 0 < c) (h : RegularH b (b^J) c H) :
    c < 1 ∧ c^2 * (J:ℝ) < 2 := by
  have hlo := h.le_card
  rw [Nat.cast_pow,log_pow] at hlo
  constructor
  · apply (OrbitCapacity.unit hb hJ hc h).lt_of_ne
    intro he
    subst c
    have hhi := h.card_le
    rw [Nat.cast_pow,log_pow,inv_one] at hhi
    have hn : (H.card:ℝ) = (J:ℝ)*log b := by linarith only [hlo,hhi]
    apply OrbitLog.no_square (n := H.card^2) hb (pow_pos hJ 2)
    rw [Nat.cast_pow,Nat.cast_pow,hn,mul_pow]
  · apply (OrbitCapacity.packing hb hc h).lt_of_ne
    intro he
    have hn : (H.card:ℝ) = c*((J:ℝ)*log b) := by
      refine le_antisymm (le_of_mul_le_mul_right ?_ hc) hlo
      have he' := congrArg (fun x : ℝ => x * log b) he
      linarith only [he',OrbitCapacity.span hb h]
    apply OrbitLog.no_square (n := H.card^2) hb (Nat.mul_pos (by decide : 0 < 2) hJ)
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,hn]
    have he' := congrArg (fun x : ℝ => x * J * (log b)^2) he
    linarith only [he']

theorem cofinal_iff (hJ : 0 < J) (hc : 0 < c) :
    (∃ᶠ b : ℕ in atTop, ∃ H : Band, RegularH b (b^J) c H) ↔
      c < 1 ∧ c^2 * (J:ℝ) < 2 := by
  constructor
  · intro h
    obtain ⟨b,⟨H,hH⟩,hb⟩ := (h.and_eventually (eventually_ge_atTop 2)).exists
    exact strict hb hJ hc hH
  · rintro ⟨hu,hp⟩
    exact (OrbitCapacity.eventual hc hu hp hJ).frequently

theorem eventual_iff (hJ : 0 < J) (hc : 0 < c) :
    (∀ᶠ b : ℕ in atTop, ∃ H : Band, RegularH b (b^J) c H) ↔
      c < 1 ∧ c^2 * (J:ℝ) < 2 :=
  ⟨fun h => (cofinal_iff hJ hc).mp h.frequently,
   fun h => OrbitCapacity.eventual hc h.1 h.2 hJ⟩

theorem exists_iff (hJ : 0 < J) (hc : 0 < c) :
    (∃ b : ℕ, 2 ≤ b ∧ ∃ H : Band, RegularH b (b^J) c H) ↔
      c < 1 ∧ c^2 * (J:ℝ) < 2 := by
  constructor
  · rintro ⟨b,hb,H,h⟩
    exact strict hb hJ hc h
  · intro h
    exact ((eventually_ge_atTop 2).and ((eventual_iff hJ hc).mpr h)).exists

end FieldTarget.OrbitStrict

#print axioms FieldTarget.OrbitStrict.strict
#print axioms FieldTarget.OrbitStrict.cofinal_iff
#print axioms FieldTarget.OrbitStrict.eventual_iff
#print axioms FieldTarget.OrbitStrict.exists_iff
