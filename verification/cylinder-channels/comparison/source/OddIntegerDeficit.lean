import OddIntegerAngle

/-!
# Positive integer-grid deficit with a quadratic telescoping weight
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds QuartetRadius Real
noncomputable section

def integerDeficit (n : ℕ) : ℝ := 2 / endpoint n - rawPair n

def logHeight (n : ℕ) : ℝ := log (21*(n:ℝ))

theorem logHeight_mono {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    logHeight n ≤ logHeight m := by
  unfold logHeight
  exact log_le_log (by positivity) (by gcongr)

theorem height_log (n : ℕ) : levelHeight n ≤ logHeight (n+1) := by
  have h := Real.log_le_log (exp_pos _) (level_growth n).2
  simpa [logHeight] using h

theorem integer_identity (n : ℕ) :
    integerDeficit n =
      2 * ((levelHeight n)^2 - (endpoint n - x (levelHeight n))*x (levelHeight n)) /
        (endpoint n * ((x (levelHeight n))^2+(levelHeight n)^2)) := by
  have hp : 0 < endpoint n := by unfold endpoint; positivity
  have ht := (levelHeight_spec n).1
  have hd : 0 < (x (levelHeight n))^2+(levelHeight n)^2 := by positivity
  unfold integerDeficit rawPair
  dsimp only
  field_simp
  ring

theorem integer_positive (n : ℕ) : 0 < integerDeficit n := by
  rw [integer_identity]
  have hp : 0 < endpoint n := by unfold endpoint; positivity
  have ht := (levelHeight_spec n).1
  have hg := sub_pos.mpr (angle_product n).2
  positivity

private theorem lower_product {n : ℕ} (hn : 0 < n) :
    π^3 * (n:ℝ)*((n:ℝ)+1)^2 ≤
      endpoint n * ((x (levelHeight n))^2+(levelHeight n)^2) := by
  have hp : 0 < position n := by unfold position; positivity
  have hv : π^2*((n:ℝ)*((n:ℝ)+1)) ≤ position n^2 := by
    rw [position,mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  calc
    _ = endpoint n * (π^2*((n:ℝ)*((n:ℝ)+1))) := by unfold endpoint; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by unfold endpoint; positivity)
      exact hv.trans ((pow_le_pow_left₀ hp.le (level_coordinates n).2.1 2).trans
        (le_add_of_nonneg_right (sq_nonneg _)))

theorem integer_bound {n : ℕ} (hn : 0 < n) :
    integerDeficit n ≤ 2 * logHeight (n+1)^2 / (π^3 * (n:ℝ)*((n:ℝ)+1)^2) := by
  rw [integer_identity]
  apply div_le_div₀ (by positivity) _ (by positivity) (lower_product hn)
  have hx := (show (0:ℝ) < position n by unfold position; positivity).trans_le
    (level_coordinates n).2.1
  have ht := pow_le_pow_left₀ (levelHeight_spec n).1.le (height_log n) 2
  linarith [mul_nonneg (angle_product n).1 hx.le]

theorem integer_telescoping {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : logHeight (n+1) ≤ B) :
    integerDeficit n ≤ B^2 / (π^3*(n:ℝ)^2) - B^2 / (π^3*((n:ℝ)+1)^2) := by
  have hL := (levelHeight_spec n).1.trans_le (height_log n)
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (integer_bound hn).trans
  calc
    _ ≤ 2 * B^2 / (π^3 * (n:ℝ)*((n:ℝ)+1)^2) := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [sq_nonneg B]

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.logHeight_mono
#print axioms SuperZeta.RelativeSeries.height_log
#print axioms SuperZeta.RelativeSeries.integer_identity
#print axioms SuperZeta.RelativeSeries.integer_positive
#print axioms SuperZeta.RelativeSeries.integer_bound
#print axioms SuperZeta.RelativeSeries.integer_telescoping
