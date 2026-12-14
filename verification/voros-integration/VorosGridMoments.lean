import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Local first inverse-zero moment receiver in the doubled coordinate.
The three input jets must come from the completed entire function, not
the uncompleted Dedekind zeta or the Dottie root list. -/
noncomputable section
namespace SuperZeta.Voros
open Filter Topology

def firstMoment (x dx ddx : ℂ) : ℂ := (ddx/x-(dx/x)^2)/8

theorem firstMoment_tendsto {a b c : ℕ → ℂ} {x dx ddx : ℂ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 dx))
    (hc : Tendsto c atTop (𝓝 ddx)) (hx : x ≠ 0) :
    Tendsto (fun n => firstMoment (a n) (b n) (c n)) atTop
      (𝓝 (firstMoment x dx ddx)) := by
  unfold firstMoment
  exact ((hc.div ha hx).sub ((hb.div ha hx).pow 2)).div_const 8

/-- Logarithmic second-derivative receiver for a product of two jets.
The factors must be nonzero at the center. -/
theorem firstMoment_product (x dx ddx y dy ddy : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    firstMoment (x*y) (dx*y+x*dy) (ddx*y+2*dx*dy+x*ddy) =
      firstMoment x dx ddx + firstMoment y dy ddy := by
  unfold firstMoment
  field_simp [hx, hy]
  <;> ring

end SuperZeta.Voros
#print axioms SuperZeta.Voros.firstMoment_tendsto
#print axioms SuperZeta.Voros.firstMoment_product
