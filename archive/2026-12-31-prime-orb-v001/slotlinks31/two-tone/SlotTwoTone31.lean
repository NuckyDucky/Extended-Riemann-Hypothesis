import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace SlotTwoTone31
open scoped ComplexConjugate

def first (z w : ℂ) (a b : ℝ) : ℂ := (a : ℂ) * z + (b : ℂ) * w

/-- The input consists of the known nodes and the measured complex moment alone. -/
def decode (z w m : ℂ) : ℝ := ((m + z * w * conj m) / (z + w)).re

private theorem unit_prod (z : ℂ) (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

/-- Coincident nodes are allowed when only the total is sought. -/
theorem recover (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hs : z + w ≠ 0)
    (a b : ℝ) : decode z w (first z w a b) = a + b := by
  have eq : (first z w a b + z * w * conj (first z w a b)) / (z+w) =
      ((a+b : ℝ) : ℂ) := by
    apply (div_eq_iff hs).2
    simp only [first, map_add, map_mul, Complex.conj_ofReal, Complex.ofReal_add]
    calc
      _ = (a : ℂ) * z + (b : ℂ) * w + (a : ℂ) * w * (z * conj z) +
          (b : ℂ) * z * (w * conj w) := by ring
      _ = _ := by rw [unit_prod z hz, unit_prod w hw]; ring
  unfold decode
  rw [eq, Complex.ofReal_re]

/-- The failure occurs even with nonnegative weights and distinct unit nodes. -/
theorem collision :
    ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ z ≠ w ∧ z + w = 0 ∧
      first z w 1 1 = first z w 0 0 ∧ (1:ℝ) + 1 ≠ 0 + 0 := by
  refine ⟨1, -1, ?_⟩
  norm_num [first, Complex.norm_def]

theorem two_tone :
    (∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → z + w ≠ 0 →
      ∀ a b : ℝ, decode z w (first z w a b) = a+b) ∧
    (∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ z ≠ w ∧ z + w = 0 ∧
      first z w 1 1 = first z w 0 0 ∧ (1:ℝ) + 1 ≠ 0 + 0) :=
  ⟨recover, collision⟩

#print axioms recover
#print axioms collision
#print axioms two_tone
end SlotTwoTone31

