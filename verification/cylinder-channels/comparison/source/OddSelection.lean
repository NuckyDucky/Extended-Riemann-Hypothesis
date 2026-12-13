import OddCorrected
import OddChoices

/-!
# A single independent choice across all corrected samples
-/
namespace SuperZeta.OddScale

open Set
noncomputable section
local notation "Qbar" => algebraicClosure ℚ ℂ

def fullSample (n : ℕ) := UnitSpectrum.continuation (arg n)
def correctionSample (n : ℕ) := Reference.entireCorrection 1 (arg n)

/-- The selection retains π and takes exactly one of the two original
values at each half-integer starting with 3/2. -/
def IndependentSelection : Prop :=
  ∃ y : Option ℕ → ℂ, AlgebraicIndependent Qbar y ∧ y none = (Real.pi : ℂ) ∧
    ∀ n : ℕ, y (some n) = fullSample n ∨ y (some n) = correctionSample n

theorem independent_selection (h : AlgebraicIndependent Qbar readings) :
    IndependentSelection := by
  apply choose_from_differences
  convert h using 1
  funext i
  cases i <;> rfl

/-- One of the two original sequences contains an infinite independent
subfamily. This theorem does not specify in advance which one. -/
theorem infinite_side (h : IndependentSelection) :
    ∃ s : Set ℕ, s.Infinite ∧
      (AlgebraicIndependent Qbar (fun i : s => fullSample i) ∨
       AlgebraicIndependent Qbar (fun i : s => correctionSample i)) := by
  obtain ⟨y,hy,_,hpair⟩ := h
  let s : Set ℕ := {n | y (some n) = fullSample n}
  have hi (t : Set ℕ) : AlgebraicIndependent Qbar (fun i : t => y (some i)) :=
    hy.comp (fun i : t => some i.val) (fun _ _ he => Subtype.ext (Option.some.inj he))
  by_cases hs : s.Infinite
  · refine ⟨s,hs,Or.inl ?_⟩
    have he : (fun i : s => fullSample i) = fun i : s => y (some i) :=
      funext fun i => (show y (some i) = fullSample i from i.prop).symm
    rw [he]
    exact hi s
  · have hsc : (sᶜ : Set ℕ).Infinite := (Set.not_infinite.mp hs).infinite_compl
    refine ⟨sᶜ,hsc,Or.inr ?_⟩
    have he : (fun i : ↥(sᶜ : Set ℕ) => correctionSample i) =
        fun i : ↥(sᶜ : Set ℕ) => y (some i) :=
      funext fun i => ((hpair i).resolve_left i.prop).symm
    rw [he]
    exact hi sᶜ

end
end SuperZeta.OddScale
#print axioms SuperZeta.OddScale.independent_selection
#print axioms SuperZeta.OddScale.infinite_side
