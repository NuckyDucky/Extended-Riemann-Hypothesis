import AxiomDedekindStableChallenge
import HuTransportedProof

/-! Stable import of the actual exported AxiomMath proof at its original type. -/
namespace DedekindZetaZeroFree

theorem dedekindZeta_ne_zero
    (K : Type) [Field K] [NumberField K] :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0 :=
  HuArchived.DedekindZetaZeroFree.dedekindZeta_ne_zero K

#check @dedekindZeta_ne_zero
#print axioms dedekindZeta_ne_zero

end DedekindZetaZeroFree
