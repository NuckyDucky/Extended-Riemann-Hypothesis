import SuperZeta.CylinderAdaptiveProjection
import SuperZeta.MellinCylinderShell

namespace SuperZeta.MellinCylinderRotation
open CylinderPhase

/-- Each shift may depend on the prime, while the log radius comes from
the successive Mellin readings at the prime's nearest spire quartet. -/
theorem adaptive_root_marks (h : ℕ → ℝ)
    (cap : ∀ p : ℕ, Real.pi < (p:ℝ) → (h p)^2 ≤ p)
    (p : ℕ) (hp : Real.pi < (p:ℝ)) :
    |rootMark (h p) p-1| ≤ (2*|2*Real.pi|)*(Real.pi/((p:ℝ)-Real.pi)) :=
  projection_adaptive_bound hp (cap p hp) (nearest_root_bound p hp)

end SuperZeta.MellinCylinderRotation

#print axioms SuperZeta.MellinCylinderRotation.adaptive_root_marks
