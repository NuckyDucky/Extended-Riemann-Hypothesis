import FormalTargets.BombieriLangHypersurface

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalTargetSeventhPass
open MvPolynomial
open BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm

/-- Explicit symbolic comparison of the two exact degree/coefficient budgets.
The source size g' need not equal the equation complexity g. The two
quantitative domination premises must be supplied, not assumed away. -/
theorem hypersurface_budget_le (G H : ℕ → ℕ) (g g' d D : ℕ)
    (hexp : (G g' + 3) ^ (g' + 2) ≤ (H g + 3) ^ (g + 2))
    (hdegree : d * G (g' + d) ≤ H (g + d)) :
    2 ^ (G g' + 3) ^ (g' + 2) +
      2 ^ (20 * (d + 1) ^ 2 * (d * G (g' + d) * (Nat.log 2 D + 2) + 1)) ≤
    2 ^ (H g + 3) ^ (g + 2) +
      2 ^ (20 * (d + 1) ^ 2 * (H (g + d) * (Nat.log 2 D + 2) + 1)) := by
  have hmul : d * G (g' + d) * (Nat.log 2 D + 2) + 1 ≤
      H (g + d) * (Nat.log 2 D + 2) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hdegree) 1
  have hscaled := Nat.mul_le_mul_left (20 * (d + 1) ^ 2) hmul
  exact Nat.add_le_add (by gcongr) (by gcongr)

theorem bounded_mono {σ : Type} {a b : ℕ} (h : a ≤ b)
    {P : MvPolynomial σ ℤ} (hP : Bounded a P) : Bounded b P := by
  refine ⟨hP.1.trans h, hP.2.trans ?_⟩
  gcongr

/-- Reuse the same integer polynomial; no new equation, point, or geometric
witness is fabricated. This is the quantitative part of the transport only. -/
theorem transport_hypersurface_budget {σ : Type} (G H : ℕ → ℕ) (g g' d D : ℕ)
    (hexp : (G g' + 3) ^ (g' + 2) ≤ (H g + 3) ^ (g + 2))
    (hdegree : d * G (g' + d) ≤ H (g + d))
    (P : MvPolynomial σ ℤ)
    (hP : Bounded (2 ^ (G g' + 3) ^ (g' + 2) +
      2 ^ (20 * (d + 1) ^ 2 * (d * G (g' + d) * (Nat.log 2 D + 2) + 1))) P) :
    Bounded (2 ^ (H g + 3) ^ (g + 2) +
      2 ^ (20 * (d + 1) ^ 2 * (H (g + d) * (Nat.log 2 D + 2) + 1))) P :=
  bounded_mono (hypersurface_budget_le G H g g' d D hexp hdegree) hP

#check @hypersurface_budget_le
#check @transport_hypersurface_budget
#print axioms hypersurface_budget_le
#print axioms bounded_mono
#print axioms transport_hypersurface_budget
end FormalTargetSeventhPass
