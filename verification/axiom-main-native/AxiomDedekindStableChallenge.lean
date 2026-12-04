import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! The exact type of AxiomMath's public dedekindZeta_ne_zero declaration
at revision 09afbb4ce6570c1615d58509dc197fc9f0956b7d. -/
namespace AxiomDedekindStableChallenge

def statement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0

end AxiomDedekindStableChallenge
