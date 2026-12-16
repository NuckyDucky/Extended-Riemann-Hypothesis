import QuarterLiftOrientation
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.LinearCombination

/-!
Carry the sign that disappears in a squared cosine coordinate. This
extension is taken before the spectral power. At zero the two signs agree.
-/
noncomputable section
namespace FieldTarget.LiuQuarter
open SuperZeta SuperZeta.Quartet

def lift (z : ℂ) : DualNumber ℂ := ⟨z,1⟩
def marked (a : ℂ) := lift (coordinate a) ^ 2

theorem value (a : ℂ) : (marked a).fst = (coordinate a)^2 := by
  rw [marked, pow_two, pow_two]
  rfl

theorem signed (a : ℂ) : (marked a).snd = 2 * coordinate a := by
  rw [marked, pow_two, DualNumber.snd_mul, two_mul]
  change coordinate a * 1 + 1 * coordinate a = _
  simp

theorem recover (a : ℂ) : (marked a).snd / 2 = coordinate a := by
  rw [signed]; ring

/-- Retain the old spectral identity and test exactly when the new readings agree. -/
theorem orientation (a s : ℂ) :
    ((marked a⁻¹).fst)^(-s) = ((marked a).fst)^(-s) ∧
    (marked a⁻¹ = marked a ↔ coordinate a = 0) := by
  obtain ⟨hc,he⟩ := QuarterLiftOrientation.swap_spectral_power a s
  rw [value,value]
  refine ⟨he,?_⟩
  constructor
  · intro h
    have ht := recover a⁻¹
    rw [h,recover,hc] at ht
    linear_combination ht / 2
  · intro hz
    rw [marked,marked,hc,hz,neg_zero]

end FieldTarget.LiuQuarter
end

#print axioms FieldTarget.LiuQuarter.recover
#print axioms FieldTarget.LiuQuarter.orientation
