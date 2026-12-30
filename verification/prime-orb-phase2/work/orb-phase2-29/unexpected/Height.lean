import RecoveryMatrix
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Uniform cost of direct extraction on reciprocal integer nodes, with arbitrary
number and placement of samples. No pricing obligation is assumed. -/
noncomputable section
namespace OrbRecovery
open FieldTarget FieldTarget.Recovery Polynomial Finset

def test : ℕ → ℂ[X]
  | 0 => 1
  | k+1 => test k + C (↑(k+1 : ℕ)) * (X * test k)

theorem test_degree (k : ℕ) : (test k).natDegree ≤ k := by
  induction k with
  | zero => simp [test]
  | succ k ih =>
    rw [test]
    apply natDegree_add_le_of_degree_le
    · omega
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_C,zero_add]
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      omega

theorem top (k : ℕ) : (test k).coeff k = (k.factorial : ℂ) := by
  induction k with
  | zero => simp [test]
  | succ k ih =>
    rw [test,coeff_add,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (test_degree k)),
      zero_add,coeff_C_mul,coeff_X_mul,ih,Nat.factorial_succ,Nat.cast_mul]

theorem step (k m : ℕ) :
    (test (k+1)).eval (Prefix.x m-1) =
    (1-(↑(k+1 : ℕ):ℂ)*(m:ℂ)⁻¹) * (test k).eval (Prefix.x m-1) := by
  have h : Prefix.x m - 1 = -((m:ℂ)⁻¹) := by
    simp [Prefix.x,Prefix.point]
  rw [test,eval_add,eval_mul,eval_C,eval_mul,eval_X,h]
  ring

theorem vanishes (k m : ℕ) (hm : 0 < m) (h : m ≤ k) :
    (test k).eval (Prefix.x m-1) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [step]
    by_cases d : m = k+1
    · rw [← d,mul_inv_cancel₀ (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0),sub_self,zero_mul]
    · rw [ih (by omega),mul_zero]

theorem small (k m : ℕ) (hm : 0 < m) :
    ‖(test k).eval (Prefix.x m-1)‖ ≤ 1 := by
  induction k with
  | zero => simp [test]
  | succ k ih =>
    by_cases h : m ≤ k+1
    · rw [vanishes _ _ hm h,norm_zero]
      exact zero_le_one
    rw [step,norm_mul]
    apply mul_le_one₀ _ (norm_nonneg _) ih
    have e : 0 < (m:ℝ) := by exact_mod_cast hm
    have v : (↑(k+1 : ℕ) : ℝ) ≤ (m:ℝ) := by exact_mod_cast (le_of_not_ge h : k+1 ≤ m)
    have d : 0 ≤ 1 - (↑(k+1 : ℕ):ℝ)*(m:ℝ)⁻¹ := by
      rw [sub_nonneg,←div_eq_mul_inv,div_le_iff₀ e,one_mul]
      exact v
    have cast : (1-(↑(k+1 : ℕ):ℂ)*(m:ℂ)⁻¹) =
        ((1-(↑(k+1 : ℕ):ℝ)*(m:ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [cast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg d]
    exact sub_le_self _ (by positivity)

theorem bounded (k m : ℕ) (hm : 0 < m) :
    ‖sectionSum (test k).coeff k m‖ ≤ 1 := by
  have e := small k m hm
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (test_degree k))] at e
  exact e

/-- Every linear functional exact on the degree k Taylor polynomials. -/
theorem cost {I : Type} [Fintype I] (k : ℕ) (m : I → ℕ) (w : I → ℂ)
    (hm : ∀ i, 0 < m i)
    (h : ∀ c : ℕ → ℂ, (∑ i, w i * sectionSum c k (m i)) = c k) :
    (k.factorial : ℝ) ≤ ∑ i, ‖w i‖ := by
  have e := h (test k).coeff
  rw [top] at e
  calc
    _ = ‖∑ i, w i * sectionSum (test k).coeff k (m i)‖ := by rw [e]; simp
    _ ≤ _ := (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (bounded _ _ (hm i)))

theorem inverse_row (k : ℕ) :
    (k.factorial : ℝ) ≤ ∑ i, ‖(table k)⁻¹ (Fin.last k) i‖ := by
  refine cost k (fun i : Fin (k+1) => i.val.succ) _ (fun _ => Nat.succ_pos _) ?_
  intro c
  simpa [extract,data,Matrix.mulVec,dotProduct] using exact_row c k 1 (by decide)

end OrbRecovery
end

#print axioms OrbRecovery.bounded
#print axioms OrbRecovery.cost
#print axioms OrbRecovery.inverse_row
