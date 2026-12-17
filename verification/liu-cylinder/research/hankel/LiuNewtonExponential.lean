import LiuNewtonMirror
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Factorial moments of a discrete exponential sum. The majorant uses
only a single point to the right of the origin in the z-coordinate. -/
noncomputable section
namespace FieldTarget.Newton
open Complex Filter Topology Metric

variable {ι : Type*}

def entry (m r : ι → ℝ) (n : ℕ) (i : ι) : ℝ :=
  m i * (r i ^ n / n.factorial)

def moment (m r : ι → ℝ) (n : ℕ) : ℝ := ∑' i, entry m r n i

theorem entry_pos {m r : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, 0 ≤ r i)
    (n : ℕ) (i : ι) : 0 ≤ entry m r n i :=
  mul_nonneg (hm i) (div_nonneg (pow_nonneg (hr i) _) (Nat.cast_nonneg _))

theorem real_row (m r : ι → ℝ) (t : ℝ) (i : ι) :
    HasSum (fun n : ℕ => entry m r n i * t^n) (m i * Real.exp (t * r i)) := by
  rw [Real.exp_eq_exp_ℝ]
  refine ((NormedSpace.expSeries_div_hasSum_exp (t*r i)).mul_left (m i)).congr_fun fun n => ?_
  dsimp only [entry]
  rw [mul_pow]
  ring

theorem complex_row (m r : ι → ℝ) (z : ℂ) (i : ι) :
    HasSum (fun n : ℕ => (entry m r n i:ℂ) * z^n)
      ((m i:ℂ) * Complex.exp (z * r i)) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine ((NormedSpace.expSeries_div_hasSum_exp (z * r i)).mul_left (m i:ℂ)).congr_fun fun n => ?_
  dsimp only [entry]
  push_cast
  rw [mul_pow]
  ring

theorem double_sum {m r : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (ht : 0 ≤ t) (h : Summable (fun i => m i * Real.exp (t*r i))) :
    Summable (fun p : ι × ℕ => entry m r p.2 p.1 * t^p.2) := by
  refine (summable_prod_of_nonneg (fun p => mul_nonneg
    (entry_pos hm hr p.2 p.1) (pow_nonneg ht p.2))).2 ⟨fun i => (real_row m r t i).summable, ?_⟩
  exact h.congr fun i => (real_row m r t i).tsum_eq.symm

theorem summable_entry {m r : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, 0 ≤ r i)
    {t : ℝ} (ht : 0 < t) (h : Summable (fun i => m i * Real.exp (t*r i))) (n : ℕ) :
    Summable (entry m r n) := by
  have hs := ((double_sum hm hr ht.le h).prod_symm.prod_factor n).div_const (t^n)
  exact hs.congr fun i => mul_div_cancel_right₀ _ (pow_ne_zero n ht.ne')

theorem exponential_sum {m r : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, 0 ≤ r i)
    (z : ℂ) (h : Summable (fun i => m i * Real.exp (‖z‖*r i))) :
    HasSum (fun n => (moment m r n:ℂ) * z^n) (∑' i, (m i:ℂ) * Complex.exp (z * r i)) := by
  let v : ι → ℕ → ℂ := fun i n => (entry m r n i:ℂ) * z^n
  have hs : Summable (Function.uncurry v) := by
    apply Summable.of_norm
    refine (double_sum hm hr (norm_nonneg z) h).congr fun p => ?_
    simp only [Function.uncurry,v,norm_mul,norm_pow,Complex.norm_of_nonneg (entry_pos hm hr _ _)]
  have he (n : ℕ) : (∑' i, v i n) = (moment m r n:ℂ) * z^n := by
    simp only [v,moment,Complex.ofReal_tsum,tsum_mul_right]
  have hsum : HasSum (fun n => ∑' i, v i n) (∑' n, ∑' i, v i n) :=
    hs.prod_symm.prod.hasSum
  rw [hs.tsum_comm] at hsum
  rw [show (∑' i, (m i:ℂ) * Complex.exp (z * r i)) = ∑' i, ∑' n, v i n from
    tsum_congr (fun i => (complex_row m r z i).tsum_eq.symm)]
  exact hsum.congr_fun (fun n => (he n).symm)

end FieldTarget.Newton
end
#print axioms FieldTarget.Newton.exponential_sum
