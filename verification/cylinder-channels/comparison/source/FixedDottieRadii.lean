import FixedDottieGrid

/-! # Exact rational geometry for the finite Dottie grid -/

namespace FieldTarget.FixedDottieMesh

def pointQ (a : Address) : ℚ × ℚ :=
  (1/2 + 32 / (128 * 32 ^ a.1), 15 * a.2 / (128 * 32 ^ a.1))

def innerQ (a : Address) : ℚ := 31 / (128 * 32 ^ a.1)

def outerQ (a : Address) : ℚ := 63 / (256 * 32 ^ a.1)

theorem rational_geometry_example :
    pointQ ⟨1,7⟩ = (65/128,105/4096) ∧
    innerQ ⟨1,7⟩ = 31/4096 ∧ outerQ ⟨1,7⟩ = 63/8192 := by
  decide +kernel

end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.rational_geometry_example
