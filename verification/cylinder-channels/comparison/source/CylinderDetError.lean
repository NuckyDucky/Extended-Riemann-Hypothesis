import CylinderDeterminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reversing a determinant error

A single strict upper determinant proves the strict comparison. Every
strict comparison yields such a determinant for *all* high precisions.
Equality belongs to the failure side.
-/
namespace FieldTarget.PrimePairs.CylinderDet
open Finset Real Filter
noncomputable section

variable (S : Finset Nat.Primes) (x : Nat.Primes → ℝ)
  (hx : ∀ p ∈ S, 0 ≤ x p)

include hx

theorem bounds (n : ℕ) :
    n * total S x - errorMass S ≤ bill S (low x n) ∧
    bill S (high x n) ≤ n * total S x + errorMass S := by
  obtain ⟨a,b,c⟩ := sandwich S x hx n
  constructor <;> linarith only [a,b,c]

theorem error_range {n : ℕ} (hn : 0 < n) :
    0 ≤ bill S (high x n) / (n:ℝ) - total S x ∧
    bill S (high x n) / (n:ℝ) - total S x ≤ errorMass S / n ∧
    0 ≤ total S x - bill S (low x n) / (n:ℝ) ∧
    total S x - bill S (low x n) / (n:ℝ) ≤ errorMass S / n := by
  have hn' : (0:ℝ) < n := by positivity
  obtain ⟨a,b,c⟩ := sandwich S x hx n
  refine ⟨sub_nonneg.mpr ((le_div_iff₀' hn').mpr b), ?_,
    sub_nonneg.mpr ((div_le_iff₀' hn').mpr a),?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [a,c]
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀' hn']
    linarith only [b,c]

theorem high_below_of_margin {u : ℝ} {n : ℕ}
    (hgap : errorMass S < n * (u - total S x)) : bill S (high x n) < n * u := by
  linarith only [(bounds S x hx n).2, hgap]

theorem precise {u : ℝ} (hu : total S x < u) :
    ∀ᶠ n : ℕ in atTop, bill S (high x n) < n * u := by
  have hd := sub_pos.mpr hu
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (errorMass S / (u - total S x)))] with n hn
  exact high_below_of_margin S x hx ((div_lt_iff₀ hd).mp hn)

theorem pass_iff {u : ℝ} :
    total S x < u ↔ ∃ n : ℕ, 0 < n ∧ bill S (high x n) < n * u := by
  constructor
  · intro h
    exact ((eventually_gt_atTop 0).and (precise S x hx h)).exists
  · rintro ⟨n, hn, hb⟩
    have h := (sandwich S x hx n).2.1.trans_lt hb
    exact lt_of_mul_lt_mul_left h (Nat.cast_nonneg _)

theorem fail_iff {u : ℝ} :
    u ≤ total S x ↔ ∀ n : ℕ, 0 < n → n * u ≤ bill S (high x n) := by
  rw [← not_lt, pass_iff S x hx]
  push Not
  rfl

/-- A failed check at finite precision either reflects a genuine excess
or leaves less than the stated error budget to the threshold. -/
theorem margin_of_failed {u : ℝ} {n : ℕ} (hn : 0 < n)
    (hf : n * u ≤ bill S (high x n)) :
    u - total S x ≤ errorMass S / n := by
  rw [le_div_iff₀' (by positivity : (0:ℝ) < n)]
  exact le_of_not_gt fun he => (high_below_of_margin S x hx he).not_ge hf

end
end FieldTarget.PrimePairs.CylinderDet

#print axioms FieldTarget.PrimePairs.CylinderDet.bounds
#print axioms FieldTarget.PrimePairs.CylinderDet.error_range
#print axioms FieldTarget.PrimePairs.CylinderDet.high_below_of_margin
#print axioms FieldTarget.PrimePairs.CylinderDet.precise
#print axioms FieldTarget.PrimePairs.CylinderDet.pass_iff
#print axioms FieldTarget.PrimePairs.CylinderDet.fail_iff
#print axioms FieldTarget.PrimePairs.CylinderDet.margin_of_failed
