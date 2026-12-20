import QuaternionPool

/-!
Control drift over an unbounded sequence of overlapping blocks. The profile
R may vary with the schedule. No convergence rate for the fitted slopes is
needed, but their limiting center and the cost bounds are hypotheses.
-/
noncomputable section
namespace FieldTarget.Spire.Block
open Finset Filter Topology
variable {ι : Type} [DecidableEq ι] (w x y : ι → ℝ)

theorem overlap_step (hw : ∀ i, 0 ≤ w i) (S T : Finset ι)
    (hs : 0 < xx S w x) (ht : 0 < xx T w x)
    (hi : 0 < xx (S ∩ T) w x) {D : ℝ} (hd : 0 ≤ D)
    (h : 2*(variance S w x y + variance T w x y) ≤ xx (S ∩ T) w x * D^2) :
    |best S w x y - best T w x y| ≤ D := by
  have hv := overlap_slopes w x y hw S T (best S w x y) (best T w x y)
  rw [loss_at_best w x y hs,loss_at_best w x y ht] at hv
  have hu := le_of_mul_le_mul_left (hv.trans h) hi
  exact (sq_le_sq₀ (abs_nonneg _) hd).mp (by simpa only [sq_abs] using hu)

theorem drift {a R : ℕ → ℝ} {c : ℝ} (hr : ∀ j, 0 ≤ R j)
    (step : ∀ j, |a j - a (j+1)| ≤ R j - R (j+1))
    (hc : Tendsto a atTop (𝓝 c)) (j : ℕ) :
    |a j - c| ≤ R j := by
  have h (n : ℕ) (hn : j ≤ n) : |a j - a n| ≤ R j - R n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      exact (abs_sub_le _ (a n) _).trans ((add_le_add ih (step n)).trans (by linarith))
  apply le_of_tendsto ((tendsto_const_nhds (x := a j)).sub hc).abs
  exact (eventually_ge_atTop j).mono fun n hn => (h n hn).trans (sub_le_self _ (hr n))

theorem fixed_center (hw : ∀ i, 0 ≤ w i) (S : ℕ → Finset ι) (R : ℕ → ℝ)
    (hr : ∀ j, 0 ≤ R j) (hm : ∀ j, R (j+1) ≤ R j)
    (hs : ∀ j, 0 < xx (S j) w x) (hi : ∀ j, 0 < xx (S j ∩ S (j+1)) w x)
    (h : ∀ j, 2*(variance (S j) w x y + variance (S (j+1)) w x y) ≤
      xx (S j ∩ S (j+1)) w x * (R j-R (j+1))^2)
    {c : ℝ} (hc : Tendsto (fun j => best (S j) w x y) atTop (𝓝 c)) (j : ℕ) :
    loss (S j) w x y c ≤ variance (S j) w x y + xx (S j) w x * R j^2 := by
  have hstep (n : ℕ) := overlap_step w x y hw (S n) (S (n+1)) (hs n) (hs _)
    (hi n) (sub_nonneg.mpr (hm n)) (h n)
  have hclose := drift hr hstep hc j
  rw [completing_square _ _ _ _ (hs _)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (hs _).le
  rw [← sq_abs, abs_sub_comm]
  exact pow_le_pow_left₀ (abs_nonneg _) hclose 2

#print axioms overlap_step
#print axioms drift
#print axioms fixed_center
end FieldTarget.Spire.Block
