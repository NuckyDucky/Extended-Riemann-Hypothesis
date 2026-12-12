import Lib.LocalGL.Green.FrobeniusOrbits

namespace ERH.ExternalResearch

open Polynomial
open scoped Classical

/-- Every reading of an actual root inherits the residue-class return law
of the pinned compact finite-field orbit theorem. -/
theorem orbit_reading_eq_of_mod {k K A : Type*} [Field k] [Finite k]
    [Field K] [Algebra k K] {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) (f : K → A) {a b : ℕ}
    (h : a ≡ b [MOD P.natDegree]) :
    f (x ^ Nat.card k ^ a) = f (x ^ Nat.card k ^ b) :=
  congrArg f ((root_pow_card_pow_eq_iff_modEq hP hx).mpr h)

theorem cubic_root_returns_iff {k K : Type*} [Field k] [Finite k]
    [Field K] [Algebra k K] {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) (hd : P.natDegree = 3) (n : ℕ) :
    x ^ Nat.card k ^ n = x ↔ 3 ∣ n := by
  rw [root_pow_card_pow_eq_self_iff hP hx, hd]

theorem root_return_indicator {k K : Type*} [Field k] [Finite k]
    [Field K] [Algebra k K] {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) (n : ℕ) :
    (if x ^ Nat.card k ^ n = x then (1 : ℤ) else 0) =
      (if P.natDegree ∣ n then 1 else 0) := by
  by_cases hd : P.natDegree ∣ n
  · have he := (root_pow_card_pow_eq_self_iff hP hx).mpr hd
    simp [he, hd]
  · have he : ¬ x ^ Nat.card k ^ n = x :=
      fun hx' => hd ((root_pow_card_pow_eq_self_iff hP hx).mp hx')
    simp [he, hd]

end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.orbit_reading_eq_of_mod
#print axioms ERH.ExternalResearch.cubic_root_returns_iff
#print axioms ERH.ExternalResearch.root_return_indicator
