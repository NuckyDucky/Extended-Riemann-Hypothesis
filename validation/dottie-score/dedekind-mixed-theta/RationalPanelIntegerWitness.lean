import RationalPanelQuadrature

namespace FieldTarget

open Finset

def rationalPanelIntegerNode {m : ℕ} (D : ℤ) (row : Fin m → ℤ × ℤ) (i : Fin m) : ℚ :=
  (row i).1 / (D : ℚ)

def rationalPanelIntegerWeight {m : ℕ} (D : ℤ) (row : Fin m → ℤ × ℤ) (i : Fin m) : ℚ :=
  (row i).2 / (D : ℚ)

/-- Multiply out the exact k-th moment before comparing the integer residual. -/
def rationalPanelIntegerMomentResidual {m : ℕ} (D : ℤ) (row : Fin m → ℤ × ℤ)
    (k : ℕ) : ℤ :=
  (1 - (-1 : ℤ) ^ (k + 1)) * D ^ (k + 1) -
    ((k : ℤ) + 1) * ∑ i, (row i).2 * (row i).1 ^ k

theorem rationalPanel_integer_node_bound {m : ℕ} {D : ℤ} {row : Fin m → ℤ × ℤ}
    (hD : 0 < D) {i : Fin m} (hi : |(row i).1| ≤ D) :
    |(rationalPanelIntegerNode D row i : ℝ)| ≤ 1 := by
  have hd : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  unfold rationalPanelIntegerNode
  push_cast
  rw [abs_div, abs_of_pos hd]
  exact (div_le_one hd).mpr (by exact_mod_cast hi)

theorem rationalPanel_integer_weight_nonneg {m : ℕ} {D : ℤ} {row : Fin m → ℤ × ℤ}
    (hD : 0 < D) {i : Fin m} (hi : 0 ≤ (row i).2) :
    0 ≤ (rationalPanelIntegerWeight D row i : ℝ) := by
  unfold rationalPanelIntegerWeight
  push_cast
  exact div_nonneg (by exact_mod_cast hi) (by exact_mod_cast hD.le)

theorem rationalPanel_integer_weight_bound {m : ℕ} {D W : ℤ} {row : Fin m → ℤ × ℤ}
    (hD : 0 < D) (hNonneg : ∀ i, 0 ≤ (row i).2) (hSum : (∑ i, (row i).2) ≤ W * D) :
    (∑ i, |(rationalPanelIntegerWeight D row i : ℝ)|) ≤ (W : ℝ) := by
  have hd : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  simp_rw [abs_of_nonneg (rationalPanel_integer_weight_nonneg hD (hNonneg _))]
  unfold rationalPanelIntegerWeight
  push_cast
  rw [← Finset.sum_div]
  exact (div_le_iff₀ hd).mpr (by exact_mod_cast hSum)

theorem rationalPanel_integer_moment_error {m k : ℕ} {D Q : ℤ} {row : Fin m → ℤ × ℤ}
    (hD : 0 < D) (hQ : 0 < Q)
    (hError : |rationalPanelIntegerMomentResidual D row k| * Q ≤
      ((k : ℤ) + 1) * D ^ (k + 1)) :
    |(panelMoment k : ℝ) - ∑ i, (rationalPanelIntegerWeight D row i : ℝ) *
      (rationalPanelIntegerNode D row i : ℝ) ^ k| ≤ 1 / (Q : ℝ) := by
  have hd : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hq : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hPositive : 0 < ((k : ℝ) + 1) * (D : ℝ) ^ (k + 1) := by positivity
  have hResidual :
      (panelMoment k : ℝ) - ∑ i, (rationalPanelIntegerWeight D row i : ℝ) *
          (rationalPanelIntegerNode D row i : ℝ) ^ k =
        (rationalPanelIntegerMomentResidual D row k : ℝ) /
          (((k : ℝ) + 1) * (D : ℝ) ^ (k + 1)) := by
    unfold panelMoment rationalPanelIntegerMomentResidual rationalPanelIntegerWeight rationalPanelIntegerNode
    push_cast
    simp_rw [div_pow, div_mul_div_comm, ← pow_succ']
    rw [← Finset.sum_div]
    field_simp [hd.ne', hk.ne', pow_succ]
  rw [hResidual, abs_div, abs_of_pos hPositive]
  apply (div_le_div_iff₀ hPositive hq).mpr
  rw [one_mul]
  exact_mod_cast hError

#print axioms rationalPanel_integer_node_bound
#print axioms rationalPanel_integer_weight_bound
#print axioms rationalPanel_integer_moment_error

end FieldTarget
