import LiuAxes
import LiuDual

/-!
Read the two products of the original oriented prime table from one dual
determinant. Its second component is also the ordinary determinant obtained
by pinning the second row to a fixed direction.
-/
noncomputable section
namespace FieldTarget.LiuOriented
open PrimePairs.CylinderDet LiuPrime LiuAxes LiuDual

def pinned (M : Square) : Square := !![M 0 0,M 0 1; -1,1]

theorem pinned_det (M : Square) :
    (pinned M).det = (paint M).det.snd := by
  rw [pair]
  change (pinned M).det = M 0 0 + M 0 1
  simp [pinned, Matrix.det_fin_two_of]

variable (S : Finset Nat.Primes) (tag : Nat.Primes → Bool) (a : Nat.Primes → ℕ)
variable (h2 : ∀ p ∈ S, 2 < p.val)
include h2

theorem two_products :
    (paint (oriented S tag a)).det =
      (side S tag a true * side S tag a false, side S tag a false) := by
  rw [pair,det_oriented S tag a h2,← side_mul S tag a]
  exact congrArg (fun z : ℤ => ((side S tag a true * side S tag a false,z) : DualNumber ℤ))
    (halves (side_odd S tag a h2 true) (side_odd S tag a h2 false)).2

theorem pinned_iff (p : Nat.Primes) :
    (p.val : ℤ) ∣ (pinned (oriented S tag a)).det ↔ p ∈ S ∧ tag p = false ∧ 0 < a p := by
  rw [pinned_det,two_products S tag a h2]
  exact side_dvd_iff S tag a p false

/-- The full weight is exact. There is no rational approximation of theta. -/
theorem dual_cost :
    LiuDual.cost (paint (oriented S tag a)).det = LiuAxes.cost S tag a := by
  have hp (b : Bool) : 0 < (side S tag a b : ℝ) := by
    rw [side_eq]
    exact_mod_cast det_pos _ _
  rw [two_products S tag a h2]
  change (1-theta)*Real.log (((side S tag a true * side S tag a false:ℤ)):ℝ) +
    theta*Real.log (side S tag a false:ℝ) = _
  rw [Int.cast_mul,Real.log_mul (hp true).ne' (hp false).ne',
    side_eq,side_eq,LiuAxes.cost,bill,bill]
  ring

theorem test (z : ℝ) :
    LiuDual.cost (paint (oriented S tag a)).det ≤ z ↔
      ∃ x y : ℤ, Lift S tag a x y ∧ x^2 - y^2 ≠ 0 ∧ height x y ≤ z := by
  rw [dual_cost S tag a h2,exact_height S tag a h2]

end FieldTarget.LiuOriented
end

#print axioms FieldTarget.LiuOriented.two_products
#print axioms FieldTarget.LiuOriented.pinned_iff
#print axioms FieldTarget.LiuOriented.test
