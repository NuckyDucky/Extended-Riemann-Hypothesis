import Lib.LocalGL.Green.FrobeniusOrbits

namespace ERH.ExternalResearch

open Polynomial
open scoped BigOperators Classical

/-- The two return indicators occurring in the cubic standard trace. -/
def traceFromReturns (d c n : ℕ) : ℤ :=
  3 * (if d * c ∣ n then 1 else 0) - (if d ∣ n then 1 else 0)

theorem trace_from_two_orbit_returns {k K : Type*} [Field k] [Finite k]
    [Field K] [Algebra k K] {P Q : k[X]}
    (hP : Irreducible P) (hQ : Irreducible Q)
    {x y : K} (hx : aeval x P = 0) (hy : aeval y Q = 0)
    (d c n : ℕ) (hPd : P.natDegree = d * c) (hQd : Q.natDegree = d) :
    (3 : ℤ) * (if x ^ Nat.card k ^ n = x then 1 else 0) -
      (if y ^ Nat.card k ^ n = y then 1 else 0) =
      traceFromReturns d c n := by
  classical
  simp [traceFromReturns, root_pow_card_pow_eq_self_iff hP hx,
    root_pow_card_pow_eq_self_iff hQ hy, hPd, hQd]

theorem traceFromReturns_period (d c n : ℕ) :
    traceFromReturns d c (n + d * c) = traceFromReturns d c n := by
  have h1 : d * c ∣ n + d * c ↔ d * c ∣ n := by
    constructor
    · intro h
      simpa using Nat.dvd_sub h (dvd_refl (d * c))
    · intro h
      exact dvd_add h (dvd_refl (d * c))
  have hdc : d ∣ d * c := dvd_mul_right d c
  have h2 : d ∣ n + d * c ↔ d ∣ n := by
    constructor
    · intro h
      simpa using Nat.dvd_sub h hdc
    · intro h
      exact dvd_add h hdc
  simp only [traceFromReturns, h1, h2]

/-- The complete six-power block sums: split, transposition, three-cycle.
These are trace sums, prior to multiplication by the signed prime weight. -/
theorem six_power_trace_totals :
    (∑ k ∈ Finset.range 6, traceFromReturns 1 1 (k + 1)) = 12 ∧
    (∑ k ∈ Finset.range 6, traceFromReturns 2 1 (k + 1)) = 6 ∧
    (∑ k ∈ Finset.range 6, traceFromReturns 1 3 (k + 1)) = 0 := by
  decide

end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.trace_from_two_orbit_returns
#print axioms ERH.ExternalResearch.traceFromReturns_period
#print axioms ERH.ExternalResearch.six_power_trace_totals
