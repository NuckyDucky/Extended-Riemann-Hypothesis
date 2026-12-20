import LiuSliceTransfer

/-!
The subexponential envelope used for the uniform comparison.
Adding a fixed constant inside the logarithmic weight makes the two
successive ratios strictly contracting, including at small x.
-/
noncomputable section
namespace Scott.Endpoint.Slice
open Real

def base (N : ℕ) (x : ℝ) := (4 * N + 1 : ℝ) + max 0 (log x)
def budget (N : ℕ) (x : ℝ) := base N x ^ N * exp (-(log x) / 2)

theorem base_pos (N : ℕ) (x : ℝ) : 0 < base N x :=
  add_pos_of_pos_of_nonneg (by positivity) (le_max_left _ _)

theorem budget_pos (N : ℕ) (x : ℝ) : 0 < budget N x :=
  mul_pos (pow_pos (base_pos N x) N) (exp_pos _)

theorem base_growth (N : ℕ) {d x : ℝ} (hd : 1 ≤ d) (hx : 0 < x) :
    base N (d*x) ^ N ≤ exp (log d / 4) * base N x ^ N := by
  have h0 := log_nonneg hd
  have h1 : max 0 (log d + log x) ≤ log d + max 0 (log x) :=
    max_le (add_nonneg h0 (le_max_left _ _)) (add_le_add_right (le_max_right _ _) _)
  have h2 : base N (d*x) ≤ log d + base N x := by
    unfold base
    rw [log_mul (zero_lt_one.trans_le hd).ne' hx.ne']
    linarith only [h1]
  let A := (4 * N + 1 : ℝ)
  have ha : 0 < A := by unfold A; positivity
  have h3 : A ≤ base N x := le_add_of_nonneg_right (le_max_left _ _)
  have h4 : log d ≤ log d / A * base N x := by
    calc
      log d = log d / A * A := (div_mul_cancel₀ _ ha.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (div_nonneg h0 ha.le)
  have hx' := (base_pos N x).le
  have h5 : base N (d*x) ≤ exp (log d / A) * base N x := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _) hx')
    rw [add_mul,one_mul]
    exact h2.trans (add_le_add_left h4 _)
  have h6 : (N : ℝ) * (log d / A) ≤ log d / 4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ha).mpr
    unfold A
    linarith only [h0]
  apply (pow_le_pow_left₀ (base_pos N _).le h5 N).trans
  rw [mul_pow,← exp_natCast_mul]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr h6) (pow_nonneg hx' _)

theorem budget_growth (N : ℕ) {d x : ℝ} (hd : 1 ≤ d) (hx : 0 < x) :
    budget N (d*x) ≤ exp (-(log d) / 4) * budget N x := by
  unfold budget
  apply (mul_le_mul_of_nonneg_right (base_growth N hd hx) (exp_pos _).le).trans_eq
  rw [log_mul (zero_lt_one.trans_le hd).ne' hx.ne']
  calc
    _ = base N x ^ N * (exp (log d / 4) * exp (-(log d + log x) / 2)) := by ring
    _ = base N x ^ N * (exp (-(log d) / 4) * exp (-(log x) / 2)) := by
      rw [← exp_add,← exp_add]
      congr 2
      ring
    _ = _ := by ring

theorem budget_mono (N : ℕ) (d : ℝ) (hd : 1 ≤ d) (x : ℝ) (hx : 0 < x) :
    budget N (d*x) ≤ budget N x := by
  have h : exp (-(log d) / 4) ≤ 1 := exp_le_one_iff.mpr (by linarith [log_nonneg hd])
  exact (budget_growth N hd hx).trans (mul_le_of_le_one_left (budget_pos _ _).le h)

theorem budget_back (N : ℕ) {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    budget N (x/q) ≤ exp (log q / 2) * budget N x := by
  have he := log_div hx.ne' (zero_lt_one.trans hq).ne'
  have hb : base N (x/q) ≤ base N x := by
    unfold base
    rw [he]
    exact add_le_add (le_refl _) (max_le_max le_rfl (sub_le_self _ (log_nonneg hq.le)))
  unfold budget
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (base_pos _ _).le hb N)
    (exp_pos _).le).trans_eq
  rw [he,show -(log x - log q) / 2 = log q / 2 + -(log x) / 2 by ring,exp_add]
  ring

theorem budget_envelope (N : ℕ) {q : ℝ} (hq : 1 < q) :
    Envelope q (exp (-(log q) / 4)) (exp (log q / 2)) (budget N) := by
  have h := log_pos hq
  refine ⟨hq,fun x _ => (budget_pos _ _).le,fun _ hx => budget_growth _ hq.le hx,
    fun _ hx => budget_back _ hq hx,exp_lt_one_iff.mpr (by linarith),?_,(exp_pos _).le⟩
  exact (exp_lt_exp.mpr (show log q / 2 < log q by linarith)).trans_eq
    (exp_log (zero_lt_one.trans hq))

theorem polylog {w : ℕ → ℝ} {q c : ℝ} {Z : ℝ → ℝ} (N : ℕ)
    (h : Series w F Z) (hw : w 0 = 0) (hq : 1 < q)
    (ht : ∀ d, 1 ≤ d → Tails (inc Z c d)) :
    Bound (budget N) (Local q w) ↔ Uniform (budget N) Z c :=
  transfer h hw (budget_envelope N hq) (budget_mono N) ht

#print axioms base_growth
#print axioms budget_growth
#print axioms budget_back
#print axioms budget_envelope
#print axioms polylog
end Scott.Endpoint.Slice
