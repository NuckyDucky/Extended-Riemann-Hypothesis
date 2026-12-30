import PrimeHornAllRanks
import DyadicCellArea
import GreenWaveEnergy

/-! Clipped integer cells for both signs of the original sextic reading. -/
namespace GreenWaveCell
open PrimeHorn FieldTarget DyadicPrimeWindow Finset
open SuperZetaResearch.LiuComparison
open private clippedLogEndpoint from DyadicCellArea
noncomputable section

def s (U V : ℝ) := Finset.Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊

def X (m : ℕ) : ℝ := ∑ n ∈ cellIndices m, discriminant23PrimeLogWeight n

def h (U V : ℝ) (m : ℕ) : ℝ :=
  2 * (Real.exp (-(1/2:ℝ) * clippedLogEndpoint U V m) -
       Real.exp (-(1/2:ℝ) * clippedLogEndpoint U V (m+1)))

theorem h_nonneg (U V : ℝ) (m : ℕ) : 0 ≤ h U V m := by
  have log_le : Real.log (m : ℝ) ≤ Real.log ((m+1 : ℕ) : ℝ) := by
    cases m with
    | zero => simp
    | succ m => exact Real.log_le_log (by positivity) (by gcongr; omega)
  have mono : clippedLogEndpoint U V m ≤ clippedLogEndpoint U V (m+1) :=
    max_le_max le_rfl (min_le_min le_rfl log_le)
  unfold h
  apply mul_nonneg (by norm_num)
  apply sub_nonneg.mpr
  exact Real.exp_le_exp.mpr (by linarith only [mono])

theorem cell_price (U V : ℝ) (f : ℕ → ℝ) :
    positiveAreaCellSum f (1/2) U V =
      ∑ m ∈ s U V, max (h U V m * f m) 0 := by
  unfold positiveAreaCellSum s
  apply sum_congr rfl
  intro m _
  rw [show max (h U V m * f m) 0 = h U V m * max (f m) 0 by
    rw [mul_max_of_nonneg _ _ (h_nonneg U V m), mul_zero]]
  unfold h
  ring

theorem pos_cells {U V : ℝ} (hu : 0 ≤ U) (huv : U ≤ V) :
    posBlock U V = ∑ m ∈ s U V, max (h U V m * X m) 0 := by
  rw [posBlock, signed_disk_volume_eq sextic_reading_measurable,
      funext exactTraceReading_eq, ← cell_price]
  exact (positiveAreaCellSum_eq_integral discriminant23PrimeLogWeight
    (by norm_num : (0:ℝ)<1/2) hu huv).symm

theorem neg_cells {U V : ℝ} (hu : 0 ≤ U) (huv : U ≤ V) :
    negBlock U V = ∑ m ∈ s U V, max (-(h U V m * X m)) 0 := by
  let b := fun n => -discriminant23PrimeLogWeight n
  have neg (u : ℝ) : -exactTraceReading u = logWindow b (1/2) u := by

    rw [exactTraceReading_eq]
    unfold logWindow
    simp only [window_eq_sum _ (Real.exp_pos u).le, b, sum_neg_distrib, neg_mul]
  rw [negBlock, signed_disk_volume_eq (g := fun u => -exactTraceReading u) sextic_reading_measurable.neg]
  simp only [neg]
  rw [← positiveAreaCellSum_eq_integral b (by norm_num : (0:ℝ)<1/2) hu huv, cell_price]
  simp only [b, sum_neg_distrib, mul_neg, X]

theorem area_eq_cost {U V : ℝ} (hu : 0 ≤ U) (huv : U ≤ V) :
    min (posBlock U V) (negBlock U V) =
      GreenJoin.cost (s U V) (fun m => h U V m * X m) := by
  rw [pos_cells hu huv, neg_cells hu huv, GreenJoin.cost_eq_join]

theorem bound {U V : ℝ} (hu : 0 ≤ U) (huv : U ≤ V) :
    let J := min (posBlock U V) (negBlock U V)
    4 * J * (J + |∑ m ∈ s U V, h U V m * X m|) ≤
      GreenWaveEnergy.energy (s U V) (h U V) X := by
  rw [area_eq_cost hu huv]
  exact GreenWaveEnergy.bound _ _ _ (fun m _ => h_nonneg U V m)

#print axioms h_nonneg
#print axioms cell_price
#print axioms pos_cells
#print axioms neg_cells
#print axioms area_eq_cost
#print axioms bound
end
end GreenWaveCell
