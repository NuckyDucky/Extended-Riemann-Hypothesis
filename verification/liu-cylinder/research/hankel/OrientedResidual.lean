import OrientedCutoff
import ResidualBudget

/-!
# From a bounded residual to every orientation of a bounded row

The arithmetic input is a bound on the difference between a full Hankel
form and the finite prime gap. The norm bounds for the shift and its
agreement with the moments are separate inputs. This file does not certify
numerical values for a particular field.
-/
noncomputable section

namespace FieldTarget.CylinderThesis.Oriented

open NumberField Finset Extension
open NewtonReview.SquareTest.PrimeExpansion

variable (K : Type) [Field K] [NumberField K]

/-- The exact signed loss, before imposing any fixed threshold. -/
theorem signed_lower_gap {n : ℕ} (m : ℕ → Bool) (q : Row n) :
    2 * min (Gap K (coefficients q) n) (Gap K (coefficients (reflect m q)) n) =
      negScalar K m q - signedK K m q - 2 * |signedK K m q| := by
  rw [lower_gap, (recover K m q).1, signedK_eq]
  ring

/-- A strict bound at any floor has to hold in both directions. -/
theorem strict_iff {n : ℕ} (m : ℕ → Bool) (q : Row n) (B : ℝ) :
    2 * |signedK K m q| < 2 * B + negScalar K m q - signedK K m q ↔
    -B < Gap K (coefficients q) n ∧ -B < Gap K (coefficients (reflect m q)) n := by
  rw [← lt_min_iff]
  constructor <;> intro h <;> linarith only [h, signed_lower_gap K m q]

/-- Reflection preserves the coefficient envelope for every partition. -/
theorem abs_reflect {n : ℕ} (m : ℕ → Bool) (q : Row n) (i : ℕ) :
    |vector (reflect m q) i| = |vector q i| := by
  by_cases hi : i < n + 1
  · cases h : m i <;> simp [vector, liftInt, coefficients, hi, reflect, h]
  · simp [vector, liftInt, coefficients, hi]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The one-sided tail is needed only for rows up to the stated height. -/
def TailAt (a : ℕ → ℝ) (n : ℕ) (H T : ℝ) : Prop :=
  ∀ q : Row n, (∀ i < n + 1, |vector q i| ≤ H) →
    hankel a (n + 1) (vector q) - Gap K (coefficients q) n ≤ T

/-- The weighted residual and the finite tail imply a strict quaternion
inequality for every reflection of a row of height at most 10^83. -/
theorem residual_oriented (S : Shift V) {a : ℕ → ℝ}
    (he : ∀ r, (∑ k ∈ range r, ((k : ℝ) + 1) * |a k - S.moment k|) ≤ 2 / 10^167)
    {n : ℕ} (ht : TailAt K a n (10^83) (65/108))
    (q : Row n) (hq : ∀ i < n + 1, |vector q i| ≤ 10^83) (m : ℕ → Bool) :
    2 * |signedK K m q| < 2 + negScalar K m q - signedK K m q := by
  have floor (p : Row n) (hp : ∀ i < n + 1, |vector p i| ≤ 10^83) :
      -1 < Gap K (coefficients p) n :=
    residual_height S he (n + 1) (vector p) hp (ht p hp)
  have hr : ∀ i < n + 1, |vector (reflect m q) i| ≤ 10^83 := by
    intro i hi
    rw [abs_reflect]
    exact hq i hi
  simpa only [mul_one] using
    (strict_iff K m q 1).mpr ⟨floor q hq, floor (reflect m q) hr⟩

/-- Below the ceiling this covers every row, with a separate mask choice
for each row. The tail bound is still required at the chosen stage. -/
theorem residual_test (S : Shift V) {a : ℕ → ℝ}
    (he : ∀ r, (∑ k ∈ range r, ((k : ℝ) + 1) * |a k - S.moment k|) ≤ 2 / 10^167)
    {n : ℕ} (ht : TailAt K a n (10^83) (65/108)) (hn : (n : ℝ) ≤ 10^83)
    (pick : Row n → ℕ → Bool) : Test K n pick := by
  intro q
  exact (residual_oriented K S he ht q (fun i _ ↦ (coefficient_bound q i).trans hn) (pick q)).le

end FieldTarget.CylinderThesis.Oriented
end
#print axioms FieldTarget.CylinderThesis.Oriented.signed_lower_gap
#print axioms FieldTarget.CylinderThesis.Oriented.residual_oriented
#print axioms FieldTarget.CylinderThesis.Oriented.residual_test
