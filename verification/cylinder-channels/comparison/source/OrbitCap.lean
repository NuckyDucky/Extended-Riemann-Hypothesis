import OrbitRaw
import OrbitFrobChebotarev
import PaintedTower

/-!
# Raw bounds on the field weights

The degree, Frobenius weights and regular bands are those of the imported
scale. The cutoff may depend on the fixed scale parameters, while the
digit prime is chosen once for the field. Every direction is tested.
The conversion itself is in OrbitRaw and needs no comparison or analytic
assumptions. Here the comparison receives the direct Frobenius calculation.
-/

namespace FieldTarget.OrbitCap

open Filter NumberField PrimePairs
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

theorem raw_of_digit (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams) :
    Raw K Q.q P :=
  (raw_iff K Q.q P).mpr
    (CylinderComparison.no_excess K (OrbitFrob.chebotarev K (PaintedTower.analytic K)) Q hq P)

/-- For each Galois number field a single prime serves all admissible
fixed exponents and all admissible dilation constants. -/
theorem raw :
    ∃ q : ℕ, q.Prime ∧ ∀ P : ScaleParams,
      ∀ᶠ b : ℕ in atTop, let m := b ^ P.J;
        ∀ u : ℕ, m = q ^ u → ∀ L core H : Band,
          RegularL b m q L core → RegularH b m P.c H →
          ∀ g : Gal(K/ℚ), ¬ BandExcess b m q H core (Module.finrank ℚ K) (primeWeight g) := by
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  exact ⟨Q.q,Q.prime_q,raw_of_digit K Q hq.le⟩

/-- Direct scale interface for the degree-one step. -/
theorem no_excess (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), ¬ s.Excess g :=
  (raw_iff K Q.q P).mp (raw_of_digit K Q hq P)

variable {K} {k : Type} [Field k] (i : k →+* K)

omit [IsGalois ℚ K] in
theorem cap_of_raw {q : ℕ} (h : ∀ P : ScaleParams, Raw K q P) :
    RelativeGrid.Cap i q := by
  apply (RelativeGrid.cap_iff i q).mpr
  intro P
  filter_upwards [(raw_iff K q P).mp (h P)] with s hs g
  exact hs g.val⁻¹

theorem cap : ∃ q : ℕ, q.Prime ∧ RelativeGrid.Cap i q := by
  obtain ⟨q,hq,h⟩ := raw K
  exact ⟨q,hq,cap_of_raw i h⟩

end FieldTarget.OrbitCap

#print axioms FieldTarget.OrbitCap.raw_of_digit
#print axioms FieldTarget.OrbitCap.raw
#print axioms FieldTarget.OrbitCap.no_excess
#print axioms FieldTarget.OrbitCap.cap_of_raw
#print axioms FieldTarget.OrbitCap.cap
