import RecoverySeries
import OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde

/-!
# Cost of using the cylinder's analytic coordinates at growing order

The inverse-grid bound is from OpenAI math, Transcendence/Shared/Grid/Vandermonde,
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
Here the grid consists of the specific points -1/i used in RecoveryMatrix.
-/
noncomputable section
namespace FieldTarget.FiniteGrid
open Recovery OAI.NumberTheory.Transcendence

def height (k : ℕ) := Real.log (((k+1:ℕ):ℝ)^2)
def entry (k : ℕ) := Real.exp (((k+1:ℕ):ℝ) * (2 * height k + 1))
def budget (k : ℕ) := ((k+1:ℕ):ℝ) * entry k

theorem budget_nonneg (k : ℕ) : 0 ≤ budget k := by unfold budget entry; positivity

theorem separation (k : ℕ) (i j : Fin (k+1)) (hij : i < j) :
    Real.exp (-height k) ≤ ‖node i - node j‖ := by
  let a : ℝ := i.val.succ
  let b : ℝ := j.val.succ
  let m : ℝ := (k+1:ℕ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hm : 0 < m := by unfold m; positivity
  have h₁ : a ≤ m := by dsimp [a,m]; exact_mod_cast (show i.val.succ ≤ k+1 from i.isLt)
  have h₂ : b ≤ m := by dsimp [b,m]; exact_mod_cast (show j.val.succ ≤ k+1 from j.isLt)
  have gap : a+1 ≤ b := by
    dsimp [a,b]
    exact_mod_cast (show i.val.succ + 1 ≤ j.val.succ from Nat.succ_le_succ hij)
  have diff : node i - node j = -(↑((b-a)/(a*b)) : ℂ) := by
    rw [show node i = -((a:ℂ)⁻¹) by simp [a,node],
        show node j = -((b:ℂ)⁻¹) by simp [b,node]]
    push_cast
    have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
    have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
    field_simp
    ring
  rw [diff,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (div_nonneg (by linarith) (by positivity)),height,Real.exp_neg,Real.exp_log (by positivity)]
  change (m^2)⁻¹ ≤ _
  rw [inv_eq_one_div]
  exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by
    rw [sq]
    exact mul_le_mul h₁ h₂ hb.le hm.le)

theorem tame (k : ℕ) : Grid.Tame (height k) (@node k) := by
  have hh : 0 ≤ height k :=
    Real.log_nonneg (one_le_pow₀ (by exact_mod_cast Nat.succ_pos k))
  refine ⟨hh,?_,?_⟩
  · intro i
    rw [node,norm_neg,norm_inv,Complex.norm_natCast]
    exact (inv_le_one_of_one_le₀ (by exact_mod_cast i.val.succ_pos)).trans (Real.one_le_exp hh)
  · intro i j h
    rcases lt_or_gt_of_ne h with e | e
    · exact separation k i j e
    · rw [norm_sub_rev]
      exact separation k j i e

theorem inverse_entry (k : ℕ) (j i : Fin (k+1)) :
    ‖(table k)⁻¹ j i‖ ≤ entry k := by
  unfold table entry
  rw [show Classical.decEq (Fin (k+1)) = instDecidableEqFin (k+1) from Subsingleton.elim ..]
  exact Grid.small_vandermonde_inv (tame k) j i

end FieldTarget.FiniteGrid
end

#print axioms FieldTarget.FiniteGrid.budget_nonneg
#print axioms FieldTarget.FiniteGrid.separation
#print axioms FieldTarget.FiniteGrid.tame
#print axioms FieldTarget.FiniteGrid.inverse_entry
