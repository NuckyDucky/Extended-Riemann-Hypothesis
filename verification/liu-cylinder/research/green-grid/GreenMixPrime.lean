import GreenMixForce
import GreenPrimeVariance

noncomputable section
namespace GreenMix
open FieldTarget GreenTower GreenFixedCharge GreenFixedCoverage GreenFixedSuffix
open GreenWaveCell GreenPrimeVariance DyadicPrimeWindow Finset Real

variable {K : Type*} [Field K] [NumberField K] {δ u : ℝ} {T : Finset ℕ}

def W (δ u : ℝ) (T : Finset ℕ) := weighted (top δ u) T (weights δ u)

theorem transpose (E : Over K) (hu : 2 ≤ u) (hT : Full (u+1) (stop δ u) T) :
    total E (u+1) (stop δ u) T =
      baseline (top δ u) (W δ u T) - splitMass E.M (top δ u) (W δ u T) := by
  apply cells E.M T (weights δ u) (M := top δ u)
  intro i hi
  obtain ⟨hl,hr⟩ := mem_Ico.mp (hT.1 hi)
  refine ⟨le_trans (Nat.le_floor ?_) hl,hr⟩
  push_cast
  linarith [Real.add_one_le_exp (u+1)]

theorem W_eq (δ u : ℝ) (T : Finset ℕ) {n : ℕ} (hn : n < top δ u) :
    W δ u T n = log n * ∑ i ∈ T, weights δ u i *
      (if n ∈ cellIndices i then 1 else 0) := by
  have eq (k : ℕ) : shared T (weights δ u) k n =
      if k < n then ∑ i ∈ T, weights δ u i * (if n ∈ cellIndices i then 1 else 0)
      else 0 := by
    by_cases hk : k < n <;> simp [shared,flag,hk]
  simp only [W,weighted,eq,mul_ite,mul_zero]
  rw [← sum_filter,show (range (top δ u)).filter (fun k => k < n) = range n by
    ext k
    simp only [mem_filter,mem_range]
    omega, ← sum_mul,telescope]

theorem W_bounds (hT : Full (u+1) (stop δ u) T) {n : ℕ} (hn : n < top δ u) :
    0 ≤ W δ u T n ∧ W δ u T n ≤ log n * (2*exp (-(u+1)/2)) := by
  rw [W_eq δ u T hn]
  have hw (i : ℕ) : 0 ≤ weights δ u i := h_nonneg _ _ _
  have hl := Real.log_natCast_nonneg n
  constructor
  · exact mul_nonneg hl (sum_nonneg fun i _ => mul_nonneg (hw i) (by split <;> norm_num))
  · apply mul_le_mul_of_nonneg_left _ hl
    refine le_trans ?_ (width_total δ u)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hT.1 (fun i _ _ => hw i))
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (by split <;> norm_num)

theorem three (E F G : Over K) (hu : 2 ≤ u) (hT : Full (u+1) (stop δ u) T)
    {B : ℝ} (he : B < total E (u+1) (stop δ u) T)
    (hf : B < total F (u+1) (stop δ u) T) (hg : B < total G (u+1) (stop δ u) T) :
    let w := W δ u T
    let M := top δ u
    B < baseline M w - GreenPrimeVariance.lower (splitMass E.M M w) (splitMass F.M M w) (splitMass G.M M w) := by
  rw [transpose E hu hT] at he
  rw [transpose F hu hT] at hf
  rw [transpose G hu hT] at hg
  exact lt_sub_comm.mpr ((prime_bound E.M F.M G.M (top δ u) (W δ u T)).trans_lt
    (max_lt (max_lt (lt_sub_comm.mp he) (lt_sub_comm.mp hf)) (lt_sub_comm.mp hg)))

#print axioms transpose
#print axioms W_eq
#print axioms W_bounds
#print axioms three
end GreenMix

