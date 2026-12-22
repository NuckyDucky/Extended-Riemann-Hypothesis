import GreenFieldSharp
import FieldPolynomial
import SplitPrefix
import RouteA

/-! Same-field reverse implication using the analytic split-prime bounds.
No import of SharpAssembly, DerivedComparisonERH or a prime ideal estimate. -/
noncomputable section
namespace GreenFieldEquivalence
open FieldTarget FieldTarget.PrimePairs ArtinPrimitiveRootsConjecture
open OAI.NumberTheory.ExtendedRiemannHypothesis GreenFixedVerdict
variable (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]

theorem sharp (h : DedekindZetaRH M) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1/2) :
    ∃ C ≥ 0, ∃ N : ℕ, ∀ m ≥ N, |centeredSplitPrimeCellScore M m| ≤ C * (m:ℝ)^(1/2+ε) := by
  obtain ⟨g,hg,_⟩ := existsContinuation M
  exact SplitPrefix.centered_bound h hg (FieldPolynomial.growth hg) ε hε hε'

theorem plan_iff : Plan M ↔ DedekindZetaRH M :=
  ⟨GreenFieldCover.same M,fun h => GreenFieldSharp.plan M (sharp M h)⟩

theorem budget_iff : GreenFieldPulse.budget M ↔ DedekindZetaRH M :=
  (criterion M).symm.trans (plan_iff M)

theorem endpoint_iff : RouteA.endpointBudget M ↔ DedekindZetaRH M :=
  (RouteA.endpoint_iff M).trans (budget_iff M)

theorem persistent_iff_bad : Persistent M ↔ ¬ DedekindZetaRH M :=
  (persistent_iff M).trans (not_congr (plan_iff M))

theorem descend (N : Type) [Field N] [NumberField N] [IsGalois ℚ N]
    (i : M →ₐ[ℚ] N) (p : Plan N) : Plan M :=
  (plan_iff M).mpr (GreenFieldCover.descend N i p)

theorem covered_iff : GreenFieldCover.Covered M ↔ Plan M :=
  ⟨fun h => (plan_iff M).mpr (GreenFieldCover.covered h),
    fun h => ⟨M,inferInstance,inferInstance,inferInstance,AlgHom.id ℚ M,h⟩⟩

theorem upward (hp : Persistent M) : GreenFieldCover.Everywhere M :=
  GreenFieldCover.everywhere ((persistent_iff_bad M).mp hp)

theorem cutoff_zero {Z : ℂ → ℂ} (hZ : IsDedekindZeta M Z)
    {w : ℂ} (hw : w.re < 1) (hwz : Z w = 0)
    {κ δ : ℝ} (hk : 0 < κ) (hk' : κ < 1/2) (hd : 0 < δ)
    (h : ∀ t : ℝ, ∃ u ≥ t, ∃ G : ℕ → ℕ → ℕ,
      GreenFixedAverage.Allowed M κ δ u G ∧ Paid M κ δ u G) :
    w.re ≤ 1/2 + κ/(1+δ/2) := by
  apply RouteA.zero_bound M hZ hw hwz hk (half_pos hd)
  intro t
  obtain ⟨u,hu,G,hg,hp⟩ := h (max t (max 2 ((2+δ)/δ)))
  obtain ⟨ht,hu⟩ := max_le_iff.mp hu
  obtain ⟨ha,hb⟩ := max_le_iff.mp hu
  refine ⟨u+1,by linarith,by linarith,?_⟩
  rw [← GreenFieldPulse.test _ _ _ (Real.exp_pos _)]
  exact le_of_not_gt fun hbad =>
    ((pressure M hk hk' hd ha hb hbad).shortage G hg).not_ge hp

#print axioms sharp
#print axioms plan_iff
#print axioms budget_iff
#print axioms endpoint_iff
#print axioms persistent_iff_bad
#print axioms descend
#print axioms covered_iff
#print axioms upward
#print axioms cutoff_zero
end GreenFieldEquivalence
