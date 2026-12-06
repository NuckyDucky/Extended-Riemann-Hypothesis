import CompactDirichletFieldLink
import GaussianPrimeOnlyWindow

/-!
The Gaussian remainder in the epsilon notation used in the star-to-RH
argument. The first theorems check the normalization and close the rational
Dirichlet input using the published proof already linked by this project.

The final theorem asks for the quartic conclusion without an arithmetic
hypothesis. If the existing results do not discharge the bound, Lean must
report the remaining goal. No missing proof is replaced by an axiom.
-/

namespace AlpogeSuperZeta.OneSidedFieldClosure

open ArtinPrimitiveRootsConjecture Filter

noncomputable section

/-- The normalized Gaussian remainder bound in epsilon notation. -/
def GaussianEpsilonUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ C ≥ 0, ∀ᶠ x in atTop,
      archivedGaussianPrimeError x ≤ C * x ^ (-(1 / 2 : ℝ) + ε)

/-- This is exactly the theta-indexed input in the existing field theorem. -/
theorem gaussianEpsilonUpper_iff :
    GaussianEpsilonUpper ↔
      (∀ θ : ℝ, 1 / 2 < θ → θ < 1 →
        ∃ C ≥ 0, ∀ᶠ x in atTop,
          archivedGaussianPrimeError x ≤ C * x ^ (θ - 1)) := by
  constructor
  · intro h θ hθlo hθhi
    obtain ⟨C, hC, hbound⟩ :=
      h (θ - 1 / 2) (by linarith) (by linarith)
    refine ⟨C, hC, ?_⟩
    have hexp : -(1 / 2 : ℝ) + (θ - 1 / 2) = θ - 1 := by ring
    simpa only [hexp] using hbound
  · intro h ε hεlo hεhi
    obtain ⟨C, hC, hbound⟩ :=
      h (1 / 2 + ε) (by linarith) (by linarith)
    refine ⟨C, hC, ?_⟩
    have hexp : (1 / 2 : ℝ) + ε - 1 = -(1 / 2 : ℝ) + ε := by ring
    simpa only [hexp] using hbound

/-- The complete linked proof supplies the rational Dirichlet statement. -/
theorem rational_dirichlet_control : DirichletLZerosOnLine :=
  FieldTarget.publishedDirichletOnFieldPin

/-- Ordinary RH is another positive control for the imported proof. -/
theorem ordinary_rh_control : RiemannHypothesis :=
  ERH.StableCompactDirichlet.riemann_hypothesis

/-- The normalized bound closes the quartic argument. -/
theorem quartic_rh_of_epsilon_upper (h : GaussianEpsilonUpper) :
    DedekindZetaRH QuarticModel.K :=
  quartic_rh_of_archived_gaussian_prime_error
    FieldTarget.publishedDirichletOnFieldPin
    (gaussianEpsilonUpper_iff.mp h)

#check @quartic_rh_of_archived_gaussian_prime_error
#print axioms gaussianEpsilonUpper_iff
#print axioms rational_dirichlet_control
#print axioms ordinary_rh_control
#print axioms quartic_rh_of_epsilon_upper

/-- Try to close the actual field target from the imported results.
A failed search reports an unclosed goal; it is not a proof of impossibility. -/
set_option maxHeartbeats 1000000 in
theorem quartic_rh_from_existing_results :
    DedekindZetaRH QuarticModel.K := by
  apply quartic_rh_of_archived_gaussian_prime_error
    FieldTarget.publishedDirichletOnFieldPin
  intro θ hθlo hθhi
  first
  | exact?
  | aesop

end
end AlpogeSuperZeta.OneSidedFieldClosure
