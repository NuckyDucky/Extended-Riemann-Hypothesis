import SexticRootWindow
import SexticRootWindowAnalyticBridge
import CompactDirichletFieldLink

namespace PrimeHorn.SexticRotation
noncomputable section
open Set MeasureTheory Filter FieldTarget SuperZeta.CylinderWindowStability
open SuperZetaResearch.LiuComparison SuperZetaResearch.Discriminant23SplitMass
open ArtinPrimitiveRootsConjecture
open private exactTrace_eq_pulses from PrimeHornSexticWindow
open private standardTrace_abs_le_two from PrimeHornCrossings

/-- The only counting input is the cofinal bound for the marked volumes;
the rational Dirichlet input comes from its linked proof on this pin. -/
theorem sexticRH_of_marked_volumes (h : ℝ) (m : ℕ → ℝ)
    (hm : ∀ p : ℕ, Real.pi < (p:ℝ) → |m p-1| ≤ (2*|h|)*(Real.pi/((p:ℝ)-Real.pi)))
    (budget : CofinalMarkedVolumes m) : DedekindZetaRH Discriminant23GaloisField :=
  sextic_rh_of_cofinal_volumes ((compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin) 23)
    ((cofinal_marked_iff h m hm).mp budget)

/-- If the sextic critical-line statement fails, a single positive exponent
works for every relative window width. Beyond a width-dependent starting
point, the prime volume computed with the marks exceeds the exponential bound. -/
theorem eventual_marked_excess_of_rh_failure (h : ℝ) (m : ℕ → ℝ)
    (hm : ∀ p : ℕ, Real.pi < (p:ℝ) → |m p-1| ≤ (2*|h|)*(Real.pi/((p:ℝ)-Real.pi)))
    (hoff : ¬ DedekindZetaRH Discriminant23GaloisField) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > 0, ∃ U₀ : ℝ, ∀ U ≥ U₀,
      Real.exp (κ*U) < markedVolume m δ U := by
  classical
  have hbudget : ¬ CofinalMarkedVolumes m :=
    fun budget => hoff (sexticRH_of_marked_volumes h m hm budget)
  unfold CofinalMarkedVolumes at hbudget
  push Not at hbudget
  exact hbudget

end
end PrimeHorn.SexticRotation

#check @PrimeHorn.SexticRotation.sexticRH_of_marked_volumes
#check @PrimeHorn.SexticRotation.eventual_marked_excess_of_rh_failure
#print axioms PrimeHorn.SexticRotation.sexticRH_of_marked_volumes
#print axioms PrimeHorn.SexticRotation.eventual_marked_excess_of_rh_failure
