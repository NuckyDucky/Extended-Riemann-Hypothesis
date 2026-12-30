import GreenGridExact
import GreenGridScale

/-!
# Margin guards, the zero-free conclusion, and exponents below 100000

Private research file, 23 December 2026. It reuses the compiled objects
recorded in `GreenGridTranslationChecks.md` and adds no mathematics beyond
composition and the exponent bound in OpenAI's `ScaleParams`.

* `guards_vacuous`, `pair_vacuous`: for `J < 100000` there is no scale
  record with `P.J = J`, so all four guards and `Pair` hold trivially.
  The translation theorems carry content only from `J = 100000` on.
* `margin_clear`: the two margin guards at one `J ≥ 100000` give the
  zero-free region to the right of `cutoff J`, through `rows_of_margin`,
  `row_guard` and `GreenGrid.clear`.
-/

noncomputable section
namespace LadderLink
open Filter NumberField FieldTarget FieldTarget.PrimePairs RelativeSelector AxisSparse
open GreenGrid GreenGrid.Direct
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem guards_vacuous {J : ℕ} (hJ : J < 100000) (use : Gal(K/ℚ) → Prop) :
    MarginGuard K J use ∧ RowCheck K J use ∧ AreaGuard K J use ∧ Guard K J use := by
  refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, fun P hP => ?_⟩ <;>
    exact absurd P.J_large (by omega)

theorem pair_vacuous {J : ℕ} (hJ : J < 100000) : Pair K J :=
  ⟨(guards_vacuous (K := ℚ) hJ _).2.2.2, (guards_vacuous hJ _).2.2.2⟩

theorem margin_clear [IsGalois ℚ K] {J : ℕ} (hJ : 100000 ≤ J)
    (h₁ : MarginGuard ℚ J (fun g => g = 1)) (h₂ : MarginGuard K J (fun g => g ≠ 1))
    {f : ℂ → ℂ} (hf : IsContinuation K f) {z : ℂ} (hl : cutoff J < z.re) : f z ≠ 0 :=
  clear hJ ⟨row_guard (rows_of_margin h₁), row_guard (rows_of_margin h₂)⟩ hf hl

#print axioms guards_vacuous
#print axioms pair_vacuous
#print axioms margin_clear
end LadderLink
