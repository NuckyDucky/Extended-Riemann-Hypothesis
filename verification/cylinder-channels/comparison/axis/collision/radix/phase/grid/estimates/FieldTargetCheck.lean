import FiniteGridERH
import OAI.NumberTheory.ExtendedRiemannHypothesis.Rational

/-!
# Read the result in two other standard formulations

The relative proof reaches the project's all-field statement. Specialize
it to the precise critical-strip statement and then to Mathlib's RH.
The target and the conditional rational specialization come from
OpenAI math, Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
namespace FieldTarget.FiniteGrid
open OAI.NumberTheory.ExtendedRiemannHypothesis

theorem in_strip : CriticalLine := by
  intro K _ _
  obtain ⟨f,hf,agree,line⟩ := supplied_erh K
  refine ⟨f,hf,?_,agree,fun z h0 _ hz => line z h0 hz⟩
  intro hz
  have h := line 1 (by norm_num) hz
  norm_num at h

theorem explicit_strip :
    ∀ (K : Type) [Field K] [NumberField K],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
        (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
        (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) :=
  in_strip

theorem ordinary_rh : _root_.RiemannHypothesis := in_strip.riemannHypothesis

end FieldTarget.FiniteGrid

#print axioms FieldTarget.FiniteGrid.in_strip
#print axioms FieldTarget.FiniteGrid.explicit_strip
#print axioms FieldTarget.FiniteGrid.ordinary_rh
