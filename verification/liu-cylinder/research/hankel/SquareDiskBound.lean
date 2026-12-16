import SquareMellin
import SquareSteps

/-! A sublinear logarithmic bound in the squared coordinate. This argument
uses only the ideal series in its half-plane of absolute convergence and
the functional equation already present in the mixed-theta reading. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Filter Complex NumberField
open DedekindZetaZeroFree.AbelianQuotient

private theorem clear_bound {N U H M : ℝ} (hN : 1 ≤ N)
    (hU : 0 ≤ U) (hH : 0 ≤ H) (hM : 0 ≤ M) :
    (1/4 + N)*(U*H+2*M)+M ≤ (2*H+5*M)*N*(1+U) := by
  have h : 1/4 + N ≤ 2*N := by linarith
  calc
    _ ≤ 2*N*(U*H+2*M)+N*M := add_le_add
      (mul_le_mul_of_nonneg_right h (by positivity)) (le_mul_of_one_le_left hM hN)
    _ ≤ _ := by nlinarith only [mul_nonneg hH (show 0 ≤ N by linarith),
      mul_nonneg (mul_nonneg hM (show 0 ≤ N by linarith)) hU]

variable (K : Type) [Field K] [NumberField K]

theorem disk_estimate {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hp : 0 < H)
    (hH : ∀ z : ℂ, 2 ≤ z.re → ‖dedekindZeta K z‖ ≤ H)
    {x : ℂ} (hx : ‖x‖ ≤ (n:ℝ)^2) :
    ‖D K x‖ ≤ (2*H+5*‖(Theta.mixedThetaPair K).f₀‖)*(n:ℝ)^2*(1+G K n) := by
  obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  rw [norm_pow] at hx
  have hu := (sq_le_sq₀ (norm_nonneg u) (Nat.cast_nonneg n)).mp hx
  let s : ℂ := 1/2 + u
  have he : s - 1/2 = u := add_sub_cancel_left _ _
  have hl := mellin_growing_strip K hn hH s (by rw [he]; exact hu)
  have hf := congrFun (factorD K) s
  change mixedThetaEntireReading K s = D K ((s-1/2)^2) at hf
  rw [he] at hf
  have hs : ‖s*(1-s)‖ ≤ 1/4 + (n:ℝ)^2 := by
    rw [show s*(1-s) = 1/4-u^2 by unfold s; ring]
    exact (norm_sub_le _ _).trans (add_le_add (by norm_num) (by rwa [norm_pow]))
  rw [← hf,mixedThetaEntireReading]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact (add_le_add (mul_le_mul hs hl (norm_nonneg _) (by positivity)) le_rfl).trans
    (clear_bound (one_le_pow₀ hn') (G_pos K hn).le hp.le (norm_nonneg _))

/-- In particular, the field determinant has sublinear logarithmic growth
on the circles used by the Super Zeta disk estimate. -/
theorem small_D : SmallDisks (D K) := by
  obtain ⟨H,hp,hH⟩ := zeta_upper K
  let d := Module.finrank ℚ K
  let A := discNorm K * 2^d
  have hr : ∀ᶠ n : ℕ in atTop, G K (n+1) ≤ G K n * (A*(n:ℝ)^d) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [G_step K hn]
    exact mul_le_mul_of_nonneg_left (step_upper K hn) (G_pos K hn).le
  intro ε hε
  filter_upwards [eventually_ge_atTop 1,
    small_steps (u:=G K) (fun n => norm_nonneg _) hr
      (2*H+5*‖(Theta.mixedThetaPair K).f₀‖) (by positivity) 2 hε] with n hn hb
  exact fun _ hx => (disk_estimate K hn hp hH hx).trans_lt hb

end FieldTarget.NewtonReview.SquareTest
end
#print axioms FieldTarget.NewtonReview.SquareTest.small_D
