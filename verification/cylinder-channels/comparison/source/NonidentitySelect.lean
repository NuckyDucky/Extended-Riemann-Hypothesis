/-
Uses the selection and rounding framework of OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Theorem.lean
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
License in ../../external-comparison/original/lean/LICENSE.
-/
import NonidentityResidues
import PositiveSelection
namespace FieldTarget.PrimePairs.NonidentitySelect
open Filter NumberField NonidentityResidues
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private frequently_of_smoothed from CommutatorSelect
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
/-- A zero of the Galois field forces excess in its derived subgroup. -/
theorem excess_of_zero (ha : FrobAnalytic K)
    {f : ℂ → ℂ} (hf : IsContinuation K f) {ρ : ℂ}
    (hl : 1 / 2 < ρ.re) (hu : ρ.re < 1) (hz : f ρ = 0)
    (q : ℕ) (hq : 1 < q) :
    ∃ h ∈ commutator Gal(K/ℚ), h ≠ 1 ∧ ∃ P : ScaleParams, ∃ᶠ s in Scale.large q P, s.Excess h := by
  classical
  let := Fintype.ofFinite Gal(K/ℚ)
  let : Fintype (S K) := Fintype.ofFinite (S K)
  choose r hr using ha
  have hpole : ∃ g : S K, r g.val ρ ≠ 0 := by
    by_contra! h
    exact sum_ne_zero hr hf hl hu hz (Finset.sum_eq_zero fun g _ => h g)
  obtain ⟨g₀, h₀⟩ := hpole
  have hsum (x : ℝ) (hx : 1 / 2 < x) (hx' : x < 1) :
      0 ≤ (∑ g : S K, r g.val x).re :=
    sum_re_nonneg hr hf (z := ↑x) hx hx'
  have hrs (g : S K) : PrimeAnalytic (primeWeight g.val) (r g.val) (Module.finrank ℚ K) := hr _
  have hs := PositiveSelection.selects (d := Module.finrank ℚ K)
    (Gaussian.explicit (G := S K) (w := fun g => primeWeight g.val) (r := fun g => r g.val) hrs)
    (fun g => by rw [(hrs g).boundary 1 rfl, ite_eq_left rfl])
    (fun g _ => (hrs g).conj) hsum ⟨g₀, ρ, hl, hu, h₀⟩
  obtain ⟨J, hJ, h⟩ := ((eventually_ge_atTop 100000).and hs).exists
  obtain ⟨g, c, hc, h⟩ := h q hq
  exact ⟨g.val⁻¹, (commutator Gal(K/ℚ)).inv_mem g.property.1, inv_ne_one.mpr g.property.2, ⟨J, hJ, c, hc⟩,
    frequently_of_smoothed q hq _ _ (hrs g) h⟩

/-- For the embedded fields used by the prime target, the analytic input
comes from the cyclic Hecke expansion. -/
theorem excess_in_commutator (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    {f : ℂ → ℂ} (hf : IsContinuation L f) {ρ : ℂ}
    (hl : 1 / 2 < ρ.re) (hu : ρ.re < 1) (hz : f ρ = 0)
    (q : ℕ) (hq : q.Prime) :
    ∃ h ∈ commutator Gal(L/ℚ), h ≠ 1 ∧ ∃ P : ScaleParams, ∃ᶠ s in Scale.large q P, s.Excess h :=
  excess_of_zero (frobAnalytic L) hf hl hu hz q hq.one_lt

#print axioms FieldTarget.PrimePairs.NonidentitySelect.excess_of_zero
#print axioms FieldTarget.PrimePairs.NonidentitySelect.excess_in_commutator
end FieldTarget.PrimePairs.NonidentitySelect


