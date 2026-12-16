import SquareRigidity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Elementary growth estimates for the two-step gamma recurrence.
The argument only uses a polynomial upper bound on the step. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Topology

theorem polynomial_step (C : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^k < Real.exp (δ*n) := by
  have h := (tendsto_exp_mul_div_rpow_atTop k δ hδ).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually_gt_atTop C,eventually_gt_atTop 0] with n hh hn
  simp only [Function.comp_apply, Real.rpow_natCast] at hh
  exact (lt_div_iff₀ (by positivity : 0 < (n:ℝ)^k)).mp hh

/-- A polynomial step bound suffices even after multiplying by any fixed
polynomial to clear the poles and absorb the field constants. -/
theorem small_steps {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    {A : ℝ} {d : ℕ} (hr : ∀ᶠ n : ℕ in atTop, u (n+1) ≤ u n * (A*(n:ℝ)^d))
    (C : ℝ) (hC : 0 ≤ C) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^k*(1+u n) < Real.exp (ε*(n:ℝ)^2) := by
  let δ := ε/2
  have hd : 0 < δ := half_pos hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.and (polynomial_step A d hd))
  have bound (n : ℕ) (hn : N ≤ n) : u n ≤ u N * Real.exp (δ*(n:ℝ)^2) := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact le_mul_of_one_le_right (hu N) (Real.one_le_exp_iff.mpr (by positivity))
    | succ n hn ih =>
      obtain ⟨h1,h2⟩ := hN n hn
      calc
        _ ≤ u n * Real.exp (δ*n) := h1.trans (mul_le_mul_of_nonneg_left h2.le (hu _))
        _ ≤ u N * Real.exp (δ*(n:ℝ)^2) * Real.exp (δ*n) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ ≤ _ := by
          rw [mul_assoc, ← Real.exp_add, Nat.cast_succ]
          apply mul_le_mul_of_nonneg_left _ (hu _)
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n)]
  filter_upwards [eventually_ge_atTop N,polynomial_step (C*(1+u N)) k hd] with n hn hh
  have h1 : 1 ≤ Real.exp (δ*(n:ℝ)^2) := Real.one_le_exp_iff.mpr (by positivity)
  have h2 : δ*n ≤ δ*(n:ℝ)^2 := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  calc
    _ ≤ C*(n:ℝ)^k * (Real.exp (δ*(n:ℝ)^2) + u N * Real.exp (δ*(n:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 (bound n hn)) (by positivity)
    _ = C*(1+u N)*(n:ℝ)^k * Real.exp (δ*(n:ℝ)^2) := by ring
    _ < Real.exp (δ*(n:ℝ)^2) * Real.exp (δ*(n:ℝ)^2) :=
      mul_lt_mul_of_pos_right (hh.trans_le (Real.exp_le_exp.mpr h2)) (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold δ; ring

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.small_steps
