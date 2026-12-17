import LiuCylinder
import LiuDottieTurns

/-! Comparison with the historical continuation on the finite grid. -/
noncomputable section
namespace FieldTarget.LiuDottie
open OAI.NumberTheory.ExtendedRiemannHypothesis

theorem grid {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ}
    (hf : IsContinuation K f) {s : ℂ} (hp : 0 < s.re) (hz : LiuGrid.field K s = 0)
    {x y : ℝ} (hy : 0 < y) (hd : step x y ≠ 0) (hs : (2*s).im = height x y)
    (c L u : ℝ) :
    f (2*s) = 0 ∧
    Real.cos (phase c L (u + step x y / 2) (2*s)).im = -Real.cos (phase c L u (2*s)).im :=
  ⟨(LiuGrid.zeros hf hp).mp hz,(turns hy hd hs c L u).2⟩

end FieldTarget.LiuDottie

#print axioms FieldTarget.LiuDottie.grid
