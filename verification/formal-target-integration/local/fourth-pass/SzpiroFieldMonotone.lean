import FormalTargets.SzpiroConjecture
import FormalTargets.SzpiroConjectureSharp

set_option autoImplicit false
namespace FormalTargetFourthPass

/-- Transfer only the common discriminant inequality, with an explicitly larger bound. -/
theorem szpiroFieldMonotone (A B : ℕ → ℕ → ℕ)
    (hAB : ∀ d m, A d m ≤ B d m)
    (h : SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith A) :
    SzpiroConjecture.Corollaries.SzpiroFieldSharpWith B := by
  intro d m F _ _ hd W hW
  have hcast : (A d m : ℝ) ≤ (B d m : ℝ) := by
    exact_mod_cast hAB d m
  exact (h d m F hd W hW).trans (add_le_add_right hcast _)

theorem szpiroFieldOfBound
    (hC : ∀ d m : ℕ,
      7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 ≤
      SzpiroConjecture.Corollaries.szpiroFieldSharpConst
        SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant d m) :
    SzpiroConjectureSharp.OverField → SzpiroConjecture.OverField := by
  intro h
  exact szpiroFieldMonotone _ _ hC (h _ rfl).1

#print axioms szpiroFieldMonotone
#print axioms szpiroFieldOfBound
end FormalTargetFourthPass
