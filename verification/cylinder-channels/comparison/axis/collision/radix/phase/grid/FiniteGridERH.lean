import FiniteGridLimit
import RecoveryERH

/-!
# The all-field statement through one sequence of polynomials

The comparison uses the joint matrix obstruction and the field argument
from Recovery. No previously assembled all-field theorem is invoked.
The continuation interface is from OpenAI math, Apache-2.0,
0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
namespace FieldTarget.FiniteGrid
open Filter Topology SuperZeta NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis

def field (K : Type) [Field K] [NumberField K] := limit (Prefix.value K)

variable {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}

theorem tends (K : Type) [Field K] [NumberField K] (s : ℂ) :
    Tendsto (fun k => approximation (Prefix.value K) k s) atTop (𝓝 (field K s)) := by
  obtain ⟨f,hf,_⟩ := existsContinuation K
  have h := convergence (Series.entire hf) (Prefix.precision hf) s
  unfold field limit
  rw [h.limUnder_eq]
  exact h

theorem field_eq (hf : IsContinuation K f) : field K = Series.model K f :=
  limit_eq (Series.entire hf) (Prefix.precision hf)

theorem two_limits (K : Type) [Field K] [NumberField K] : field K = Recovery.reading K := by
  obtain ⟨f,hf,_⟩ := existsContinuation K
  exact (field_eq hf).trans (Recovery.reading_eq hf).symm

theorem zeros (hf : IsContinuation K f) {s : ℂ} (hs : 0 < s.re) :
    field K s = 0 ↔ f (2*s) = 0 := by
  rw [two_limits]
  exact Recovery.reading_zero hf hs

def Line : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∀ ⦃s : ℂ⦄, 0 < s.re → field K s = 0 → s.re = 1/4

theorem supplied_line : Line := by
  intro K _ _ s hs hz
  have cap := Recovery.control_of_matrix Recovery.matrix_obstruction
  apply Recovery.line cap K (H := field K) _ hs hz
  rw [two_limits]
  exact Recovery.spec K

theorem conclusion (h : Line) : _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  have hs : 0 < (z/2).re := by rw [Rooted.half]; linarith
  have hit : field F (z/2) = 0 := by
    rw [zeros hf hs,show 2*(z/2) = z by ring,hz]
  have hl := h F hs hit
  rw [Rooted.half] at hl
  linarith

theorem equivalence : Line ↔ _root_.ExtendedRiemannHypothesis.Statement := by
  refine ⟨conclusion,?_⟩
  intro h K _ _ s hs hz
  obtain ⟨f,hf,_⟩ := existsContinuation K
  obtain ⟨g,hg,hg',root⟩ := h K
  rw [zeros hf hs,hf.eq_of_agrees hg hg'] at hz
  have hl := root (2*s) (by rw [Rooted.twice]; linarith) hz
  rw [Rooted.twice] at hl
  linarith

theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement :=
  conclusion supplied_line

end FieldTarget.FiniteGrid
end
#check FieldTarget.FiniteGrid.supplied_erh

#print axioms FieldTarget.FiniteGrid.tends
#print axioms FieldTarget.FiniteGrid.field_eq
#print axioms FieldTarget.FiniteGrid.two_limits
#print axioms FieldTarget.FiniteGrid.zeros
#print axioms FieldTarget.FiniteGrid.Line
#print axioms FieldTarget.FiniteGrid.supplied_line
#print axioms FieldTarget.FiniteGrid.conclusion
#print axioms FieldTarget.FiniteGrid.equivalence
#print axioms FieldTarget.FiniteGrid.supplied_erh
