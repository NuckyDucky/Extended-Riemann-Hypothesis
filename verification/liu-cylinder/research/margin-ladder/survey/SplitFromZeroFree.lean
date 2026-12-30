import GreenGridStrip
import FieldPolynomial

/-! Survey bridge (23 Dec 2026). Composes two project-checked theorems:
a zero-free half-plane `Re z > β` for the pole-removed Dedekind continuation
gives the split-prime Chebyshev bound with exponent any `t ∈ (β, 1)`.
`GreenGrid.mass_bound` supplies the contour shift and
`FieldPolynomial.growth` discharges its polynomial-growth hypothesis.
This is the g = 1 case of the theta premise of Theorem R (and, with
K = ℚ, the plain Chebyshev theta). -/

noncomputable section
namespace Survey
open FieldTarget FieldTarget.PrimePairs ArtinPrimitiveRootsConjecture CylinderBand.Mellin
open DedekindZetaZeroFree.AbelianQuotient OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {g : ℂ → ℂ}

theorem split_mass_of_zero_free (hg : IsContinuation K g)
    {β : ℝ} (hβ : 1/2 ≤ β) (hb : β < 1)
    (nz : ∀ ⦃z : ℂ⦄, β < z.re → g z ≠ 0) {t : ℝ} (ht : β < t) (ht₁ : t < 1) :
    ∃ C ≥ 0, ∀ m : ℕ, 1 ≤ m → |SplitPrefix.mass K m - m| ≤ C * (m : ℝ)^t :=
  GreenGrid.mass_bound hβ hb nz hg (FieldPolynomial.growth hg) ht ht₁

end Survey

#print axioms Survey.split_mass_of_zero_free
