import PrimeCylinderAudit

namespace PrimeHorn.CylinderAudit
open ArtinPrimitiveRootsConjecture DyadicPrimeWindow FieldTarget MeasureTheory NumberField Set
open SuperZetaResearch.Discriminant23SplitMass SuperZetaResearch.LiuComparison
open PrefixEnvelope
open scoped Classical ComplexConjugate

/-- The five through-151 cofactors from the ordered differences, together with
the two prefix primes, certify seven distinct eligible green primes by 307. -/
theorem seven_semantic_greens_by_307 :
    let s : Finset ℕ := {59,101,167,173,211,223,307}
    s.card = 7 ∧ ∀ p ∈ s, p ≤ 307 ∧ Eligible p ∧ Green p := by
  dsimp only
  have h : ∀ p ∈ ({59,101,167,173,211,223,307} : Finset ℕ),
      p ≤ 307 ∧ p.Prime ∧ cubicRootCount p = 3 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h|h|h|h|h|h|h <;> subst p <;> decide +kernel
  refine ⟨by decide +kernel, fun p hp => ?_⟩
  obtain ⟨hle, hprime, hc⟩ := h p hp
  exact ⟨hle, (displayed_three_iff_eligible_green hprime).mp hc⟩

end PrimeHorn.CylinderAudit

#print axioms PrimeHorn.CylinderAudit.seven_semantic_greens_by_307
