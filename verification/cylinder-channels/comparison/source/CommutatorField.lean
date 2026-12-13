import CommutatorSelect
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof

namespace FieldTarget.PrimePairs.CommutatorField

open Filter ArtinPrimitiveRootsConjecture
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]

/-- Transfer failure of the project RH predicate to prime excess inside
the derived subgroup of the very same field. -/
theorem excess_of_not_rh (h : ¬ DedekindZetaRH K) (q : ℕ) (hq : q.Prime) :
    ∃ g ∈ commutator Gal(K/ℚ), ∃ P : ScaleParams, ∃ᶠ s in Scale.large q P, s.Excess g := by
  obtain ⟨f, hf, hreflect⟩ := existsContinuation K
  have hzeta : IsDedekindZeta K (meromorphicZeta f) :=
    ⟨fun _ hs => (hf.analyticAt hs).differentiableAt.differentiableWithinAt,
      fun _ hs => hf.meromorphicZeta_eq hs⟩
  by_contra no_excess
  apply h
  apply (dedekindZetaRH_iff_strip hzeta).mpr
  intro s h0 h1 hz
  have hs : s ≠ 1 := by rintro rfl; simp at h1
  have hzero := (meromorphicZeta_zero_iff hs).mp hz
  rcases lt_trichotomy s.re (1 / 2) with hl | he | hr
  · have ha : 1 / 2 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hb : (1 - s).re < 1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
    exact (no_excess (CommutatorSelect.excess_in_commutator K hf ha hb
      (hreflect s h0 h1 hzero) q hq)).elim
  · exact he
  · exact (no_excess (CommutatorSelect.excess_in_commutator K hf hr h1 hzero q hq)).elim

/-- Chebotarev input from the cyclic Hecke expansion for this field. -/
theorem field_chebotarev : Chebotarev K :=
  chebotarev K (frobAnalytic K)

#print axioms FieldTarget.PrimePairs.CommutatorField.excess_of_not_rh
#print axioms FieldTarget.PrimePairs.CommutatorField.field_chebotarev
end FieldTarget.PrimePairs.CommutatorField
