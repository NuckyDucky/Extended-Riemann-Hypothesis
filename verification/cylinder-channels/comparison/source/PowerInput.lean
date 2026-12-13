import PowerCylinder
import OAI.NumberTheory.ABC.Rational.Reduction
import OAI.NumberTheory.ABC.FiniteObstruction

/-!
# Discharge the abc input for the two prime products
-/
namespace FieldTarget.PowerRadical
open OAI.NumberTheory.ABC

theorem abc_input : Conjecture := Rational.reduction finite_obstruction

theorem cylinder_radical (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ m k : ℕ, 0 < k → turnProduct m ≠ (splitProduct m)^2 →
      ((((max (turnProduct m) ((splitProduct m)^2) : ℕ) : ℝ)^k / K)^((1+ε)⁻¹)) /
          ((turnProduct m:ℝ)*splitProduct m) ≤
        (radical (difference (turnProduct m) (splitProduct m) k) : ℝ) := by
  obtain ⟨K,hK,h⟩ := radical_lower abc_input ε hε
  refine ⟨K,hK,fun m k => ?_⟩
  obtain ⟨ha,hb,hc⟩ := cylinder_products m
  exact h _ _ k ha hb hc

end FieldTarget.PowerRadical
#print axioms FieldTarget.PowerRadical.abc_input
#print axioms FieldTarget.PowerRadical.cylinder_radical
