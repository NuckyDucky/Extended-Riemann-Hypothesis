import Goals
import FormalTargets.ExtendedRiemannHypothesis

/-! The implication uses only the two statements and Mathlib. -/
namespace PrimeOrb.Grand

theorem of_statement (h : ExtendedRiemannHypothesis.Statement) :
    GrandRH.DedekindRH.{0} := by
  intro K _ _
  obtain ⟨Z, hZ, agree, zeros⟩ := h K
  refine ⟨fun s => Z s / (s - 1), ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    have hn : s ≠ 1 := hs
    exact ((hZ s).div (differentiableAt_id.sub_const 1)
      (sub_ne_zero.mpr hn)).differentiableWithinAt
  · intro s hs
    have hn : s ≠ 1 := by
      rintro rfl
      simp at hs
    exact (congrArg (fun z : ℂ => z / (s - 1)) (agree s hs)).trans
      (mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn))
  · intro s pos lt hz
    have hn : s ≠ 1 := by
      rintro rfl
      simp at lt
    exact zeros s pos ((div_eq_zero_iff.mp hz).resolve_right (sub_ne_zero.mpr hn))

#print axioms of_statement
end PrimeOrb.Grand
