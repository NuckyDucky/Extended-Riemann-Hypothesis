module

public import AxiomDedekindStableChallenge
import AxiomDedekindTransportedProof

@[expose] public section

/-! Stable entry for the replayed original AxiomMath quantitative proof. -/
namespace DedekindZetaZeroFree.Quantitative

theorem dedekindZeta_ne_zero (K : Type) [Field K] [NumberField K] :
    ∃ f : Complex → Complex,
      DifferentiableOn Complex f (({1} : Set Complex)ᶜ) ∧
      (∀ s : Complex, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
      ∀ s : Complex, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0 :=
  AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero K

end DedekindZetaZeroFree.Quantitative
