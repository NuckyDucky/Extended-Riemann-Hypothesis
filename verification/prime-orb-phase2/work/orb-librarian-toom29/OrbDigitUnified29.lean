import OrbDigitFour29
import OrbDigitWide29

namespace PrimeOrb.DigitPolynomial29
open Polynomial

/-- Mixed digits for d = 4 and ordinary digits for all larger dyadic lengths. -/
theorem scalar_two_bits (a s : ℕ) (ha : 2 ≤ a) (x : ℤ) (hx : |x| ≤ (2 : ℤ)^s) :
    let d := (2 : ℕ)^a
    ∃ P : ℤ[X], P.eval (↑((2 : ℕ)^((s+d)/d)) : ℤ) = x ∧ P.natDegree ≤ d-1 ∧
      ∀ z : ℤ, |z| ≤ 2*(d : ℤ)-2 →
        |P.eval z| < (2 : ℤ)^(s/d+(a+1)*(d-1)-1) := by
  by_cases h : a = 2
  · subst a
    obtain ⟨P,he,hd,hz⟩ := scalar_four s x hx
    refine ⟨P, ?_, hd, ?_⟩
    · change P.eval (↑((2 : ℕ)^((s+4)/4)) : ℤ) = x
      rw [Nat.add_div_right s (by decide : 0 < 4), Nat.cast_pow, Nat.cast_ofNat]
      exact he
    · change ∀ z : ℤ, |z| ≤ 6 → |P.eval z| < (2 : ℤ)^(s/4+9-1)
      rw [show s/4+9-1 = s/4+8 by omega]
      exact hz
  exact scalar_wide a s (by omega) x hx

#print axioms scalar_two_bits
end PrimeOrb.DigitPolynomial29
