import GreenFixedAverage

/-! Transpose the choice of history at every cutoff into one nonnegative
weight on integers, used on both sides of the split-prime discrepancy. -/
noncomputable section
namespace GreenFixedCoverage
open FieldTarget DyadicPrimeWindow Finset Real GreenFixedMany GreenFixedCommon
open GreenFixedCharge GreenFixedSuffix GreenFixedAverage GreenWaveCell
open scoped Classical
variable (L : Type) [Field L] [NumberField L] {κ δ u : ℝ}

def flag (j k n : ℕ) : ℝ :=
  if n ∈ (cellIndices j).filter (fun m => k < m) then 1 else 0

def hit (n : ℕ) : ℝ :=
  if n.Prime then (if rationalPrimeSplitsCompletely L n then 1 else 0) else 0

def coverage (κ δ u : ℝ) (G : ℕ → ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (top δ u), step k *
    ∑ i ∈ ends L κ δ u, weights δ u i * flag (G k i) k n

theorem bounds (κ δ u : ℝ) (G : ℕ → ℕ → ℕ) (n : ℕ) :
    0 ≤ coverage L κ δ u G n ∧
    coverage L κ δ u G n ≤ log n * (2*exp (-(u+1)/2)) := by
  constructor
  · exact sum_nonneg fun k _ => mul_nonneg (step_nonneg k) (sum_nonneg fun i _ =>
      mul_nonneg (h_nonneg _ _ _) (by unfold flag; split <;> norm_num))
  let W := 2*exp (-(u+1)/2)
  have hb : ∑ i ∈ ends L κ δ u, weights δ u i ≤ W := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) (width_total δ u)
    exact fun i _ _ => h_nonneg _ _ _
  calc
    _ ≤ ∑ k ∈ range (top δ u), if k < n then step k * W else 0 := by
      refine sum_le_sum fun k _ => ?_
      split
      · apply mul_le_mul_of_nonneg_left _ (step_nonneg k)
        refine le_trans (sum_le_sum fun i _ => ?_) hb
        exact mul_le_of_le_one_right (h_nonneg _ _ _) (by unfold flag; split <;> norm_num)
      · rename_i h
        simp [flag,h]
    _ ≤ ∑ k ∈ range n, step k * W := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (mem_filter.mp hk).2)
        (fun k _ _ => mul_nonneg (step_nonneg k) (by unfold W; positivity))
    _ = _ := by rw [← sum_mul,telescope]

theorem expand {j M : ℕ} (k : ℕ) (hj : j < M) :
    deficit L j k = ∑ n ∈ range M,
      flag j k n * (1 / log n - (Module.finrank ℚ L : ℝ) * hit L n) := by
  simp only [flag,ite_mul,one_mul,zero_mul,← sum_filter]
  have e : (range M).filter (fun n => n ∈ (cellIndices j).filter (fun m => k < m)) =
      (cellIndices j).filter (fun m => k < m) := by
    ext n
    simp only [mem_range,mem_filter,cellIndices]
    omega
  rw [e]
  rfl

def baseline (M : ℕ) (w : ℕ → ℝ) := ∑ n ∈ range M, w n * (1 / log n)
def splitMass (M : ℕ) (w : ℕ → ℝ) :=
  (Module.finrank ℚ L : ℝ) * ∑ n ∈ range M, w n * hit L n

theorem transpose (G : ℕ → ℕ → ℕ) (hG : Allowed L κ δ u G) :
    total L κ δ u G = baseline (top δ u) (coverage L κ δ u G) -
      splitMass L (top δ u) (coverage L κ δ u G) := by
  let D := fun n : ℕ => 1 / log n - (Module.finrank ℚ L : ℝ) * hit L n
  have hs (k) (hk : k ∈ range (top δ u)) : sample L κ δ u k (G k) =
      ∑ n ∈ range (top δ u), (∑ i ∈ ends L κ δ u,
        weights δ u i * flag (G k i) k n) * D n := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hj : G k i < top δ u := lt_of_le_of_lt (hG k (mem_range.mp hk) i hi).1
      (mem_Ico.mp (mem_filter.mp hi).1).2
    rw [expand L k hj,mul_sum]
    exact sum_congr rfl fun n _ => (mul_assoc _ _ _).symm
  calc
    _ = ∑ k ∈ range (top δ u), step k * ∑ n ∈ range (top δ u),
        (∑ i ∈ ends L κ δ u, weights δ u i * flag (G k i) k n) * D n :=
      sum_congr rfl fun k hk => congrArg (step k * ·) (hs k hk)
    _ = ∑ n ∈ range (top δ u), coverage L κ δ u G n * D n := by
      simp only [coverage,mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    _ = _ := by
      rw [baseline,splitMass,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      unfold D
      ring

theorem price (G : ℕ → ℕ → ℕ) (hG : Allowed L κ δ u G) :
    total L κ δ u G ≤ exp (κ*u)/8 ↔
      baseline (top δ u) (coverage L κ δ u G) ≤
        splitMass L (top δ u) (coverage L κ δ u G) + exp (κ*u)/8 := by
  rw [transpose L G hG,sub_le_iff_le_add']

#print axioms bounds
#print axioms expand
#print axioms transpose
#print axioms price
end GreenFixedCoverage
