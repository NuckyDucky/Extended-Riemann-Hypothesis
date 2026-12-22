import GreenInsideTransfer

namespace GreenInsideAudit
open PrimeHorn PrimeHorn.AllRanks FieldTarget GreenInsideChoice GreenInsideTransfer
open GreenWordFailure (Runs)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Primes Filter

variable (P : PlaceChoices)

theorem test_iff (κ δ u : ℝ) :
    Test P κ δ u ↔ Real.exp (κ*u) < advantage P u ((1+δ)*u) ∧
      Runs 1 κ δ u ∧ Runs (-1) κ δ u := by
  constructor
  · exact fun h => ⟨h.1,h.2.1,h.2.2.1⟩
  · rintro ⟨ha,hp,hn⟩
    exact ⟨ha,hp,hn,fun a b η hT => GreenInsideBudget.calibrated P ha hT⟩

theorem tests_iff :
    (∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ : ℝ, 0 < δ →
      ∃ t : ℝ, ∀ u ≥ t, Test P κ δ u) ↔ ¬ CofinalGreenRankArea P := by
  refine ⟨?_,forced P⟩
  rintro ⟨κ,hk,hk',h⟩ good
  obtain ⟨δ,hd,small⟩ := (GreenInsideChoice.criterion P).mp good κ hk hk'
  obtain ⟨t,ht⟩ := h δ hd
  obtain ⟨u,hu,hle⟩ := small t
  exact (ht u hu).1.not_ge hle

theorem link_iff {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) :
    Link P Q ↔ (¬ CofinalGreenRankArea P →
      ∃ sa : ScaleParams, ∃ᶠ t in atTop, GreenOffsetSmooth.witness K Q.q sa t) := by
  constructor
  · intro link bad
    obtain ⟨κ,hk,hk',h⟩ := (tests_iff P).mpr bad
    exact link κ hk hk' h
  · intro build κ hk hk' h
    exact build ((tests_iff P).mp ⟨κ,hk,hk',h⟩)

#print axioms test_iff
#print axioms tests_iff
#print axioms link_iff
end GreenInsideAudit
