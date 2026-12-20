import TurnDifference

/-!
A bound for every order using just the sampled values. The constant is
independent of the order. The exact factor is attained by alternating data.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnDifference

def cost (r : ℝ) : ℕ → ℝ
  | 0 => 1 + r
  | d+1 => (1 + r / 8^(d+1)) * cost r d

theorem cost_pos {r : ℝ} (hr : 0 ≤ r) (d : ℕ) : 0 < cost r d := by
  induction d with
  | zero => rw [cost];positivity
  | succ d ih => rw [cost];positivity

theorem sharp (r : ℝ) (d : ℕ) : gain (-(r:ℂ)) d = -(cost r d : ℂ) := by
  induction d with
  | zero => rw [gain,cost];push_cast;ring
  | succ d ih => rw [gain,cost,ih];push_cast;ring

theorem norm_read {f : ℕ → ℂ} {r A : ℝ} (_hr : 0 ≤ r) {d n : ℕ}
    (h : ∀ k ≤ d+1, ‖f (8^k*n)‖ ≤ A * r^k) :
    ‖read f d n‖ ≤ A * cost r d := by
  induction d generalizing A n with
  | zero =>
    have h₀ := h 0 (by omega)
    have h₁ := h 1 (by omega)
    simp only [pow_zero,pow_one,one_mul,mul_one] at h₀ h₁
    rw [read,cost]
    linarith [norm_sub_le (f (8*n)) (f n)]
  | succ d ih =>
    have lo := ih (n:=n) (A:=A) (fun k hk => h k (by omega))
    have hi := ih (n:=8*n) (A:=A*r) (by
      intro k hk
      have t := h (k+1) (by omega)
      rw [pow_succ, mul_assoc, pow_succ'] at t
      rwa [mul_assoc])
    rw [read,cost]
    calc
      _ ≤ ‖read f d n‖ + ‖read f d (8*n) / 8^(d+1)‖ := norm_sub_le _ _
      _ = ‖read f d n‖ + ‖read f d (8*n)‖ / (8:ℝ)^(d+1) := by
        rw [norm_div,norm_pow];norm_num
      _ ≤ A * cost r d + (A*r*cost r d) / (8:ℝ)^(d+1) := by gcongr
      _ = _ := by ring

theorem cost_eight (k : ℕ) : cost 8 (k+1) ≤ 3 * (7 - (1/8:ℝ)^k) := by
  induction k with
  | zero => norm_num [cost]
  | succ k ih =>
    have ht : (8:ℝ) / 8^(k+1+1) = (1/8:ℝ)^(k+1) := by
      rw [pow_succ,div_pow,one_pow]
      field_simp
    rw [cost,ht]
    calc
      _ ≤ (1 + (1/8:ℝ)^(k+1)) * (3 * (7 - (1/8:ℝ)^k)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by
        rw [pow_succ]
        nlinarith [sq_nonneg ((1/8:ℝ)^k)]

theorem uniform_cost (d : ℕ) : cost 8 d ≤ 21 := by
  cases d with
  | zero => norm_num [cost]
  | succ k => linarith [cost_eight k,show 0 ≤ (1/8:ℝ)^k by positivity]

theorem uniform_error {f : ℕ → ℂ} {A : ℝ} {d n : ℕ}
    (h : ∀ k ≤ d+1, ‖f (8^k*n)‖ ≤ A * 8^k) :
    ‖read f d n‖ ≤ 21 * A := by
  have a := h 0 (by omega)
  simp only [pow_zero,one_mul,mul_one] at a
  have ha := (norm_nonneg _).trans a
  rw [mul_comm]
  exact (norm_read (by norm_num : (0:ℝ) ≤ 8) h).trans
    (mul_le_mul_of_nonneg_left (uniform_cost d) ha)

#print axioms sharp
#print axioms norm_read
#print axioms uniform_error
end FieldTarget.CylinderThesis.TurnDifference
