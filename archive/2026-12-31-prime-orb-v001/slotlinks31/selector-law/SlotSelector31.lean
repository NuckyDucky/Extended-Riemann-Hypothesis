import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SlotSelector31

/-- The signed channels are normalized before squaring. -/
theorem squares (u v : ℝ) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) :
    ((u + v) / 2) ^ 2 = (1 + u * v) / 2 ∧
    ((u - v) / 2) ^ 2 = (1 - u * v) / 2 := by
  constructor
  · calc
      _ = (u ^ 2 + v ^ 2 + 2 * u * v) / 4 := by ring
      _ = _ := by rw [hu, hv]; ring
  · calc
      _ = (u ^ 2 + v ^ 2 - 2 * u * v) / 4 := by ring
      _ = _ := by rw [hu, hv]; ring

/-- Negating both marks preserves the selector and reverses both readings. -/
theorem negate (u v : ℝ) :
    (-u) * (-v) = u * v ∧
    (-u + -v) / 2 = -((u + v) / 2) ∧
    (-u - -v) / 2 = -((u - v) / 2) := by
  constructor
  · ring
  constructor <;> ring

/-- Even a decoder allowed the product and both channel energies fails on
the mixed pair alone. Its output is the signed difference channel. -/
theorem mixed :
    ¬ ∃ f : ℝ → ℝ → ℝ → ℝ, ∀ u v : ℝ, u ^ 2 = 1 → v ^ 2 = 1 → u * v = -1 →
      f (u * v) (((u + v) / 2) ^ 2) (((u - v) / 2) ^ 2) = (u - v) / 2 := by
  rintro ⟨f, hf⟩
  have h := hf 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  have k := hf (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h k
  exact (by norm_num : (1 : ℝ) ≠ -1) (h.symm.trans k)

/-- Both selector values lose the first mark. -/
theorem no_first (u v : ℝ) (hu : u ^ 2 = 1) (f : ℝ → ℝ) :
    ¬ (f (u * v) = u ∧ f ((-u) * (-v)) = -u) := by
  rw [(negate u v).1]
  rintro ⟨h, k⟩
  have hz : u = 0 := CharZero.eq_neg_self_iff.mp (h.symm.trans k)
  rw [hz] at hu
  norm_num at hu

theorem selector_law (u v : ℝ) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) :
    ((u + v) / 2) ^ 2 = (1 + u * v) / 2 ∧
    ((u - v) / 2) ^ 2 = (1 - u * v) / 2 ∧
    (-u) * (-v) = u * v ∧
    (-u + -v) / 2 = -((u + v) / 2) ∧
    (-u - -v) / 2 = -((u - v) / 2) ∧
    (∀ f : ℝ → ℝ, ¬ (f (u * v) = u ∧ f ((-u) * (-v)) = -u)) ∧
    ¬ ∃ f : ℝ → ℝ → ℝ → ℝ, ∀ x y : ℝ, x ^ 2 = 1 → y ^ 2 = 1 → x * y = -1 →
      f (x * y) (((x + y) / 2) ^ 2) (((x - y) / 2) ^ 2) = (x - y) / 2 := by
  obtain ⟨a,b⟩ := squares u v hu hv
  obtain ⟨c,d,e⟩ := negate u v
  exact ⟨a,b,c,d,e,no_first u v hu,mixed⟩

#print axioms squares
#print axioms negate
#print axioms mixed
#print axioms no_first
#print axioms selector_law

end SlotSelector31
