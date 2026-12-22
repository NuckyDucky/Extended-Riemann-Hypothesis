import GreenFixedVerdict

/-! Actual weighted split-prime masses. One set of cell weights is held
fixed across three fields. The winning field may depend on those weights. -/
noncomputable section
namespace GreenPrimeVariance
open FieldTarget GreenFixedCoverage GreenFixedSuffix Real Finset

def mean (x y z : ℝ) := (x+y+z)/3
def spread (x y z : ℝ) :=
  (x-mean x y z)^2 + (y-mean x y z)^2 + (z-mean x y z)^2
def lower (x y z : ℝ) := mean x y z + √(spread x y z / 6)

theorem lower_le (x y z m : ℝ) (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m) :
    lower x y z ≤ m := by
  rw [lower,← le_sub_iff_add_le']
  apply Real.sqrt_le_iff.mpr
  constructor
  · unfold mean; linarith
  · unfold spread mean
    linear_combination
      (1/3) * mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) +
      (1/3) * mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz) +
      (1/3) * mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz)

theorem pair_le (x y z : ℝ) : (x+y)/2 ≤ lower x y z := by
  rw [lower,← sub_le_iff_le_add']
  apply Real.le_sqrt_of_sq_le
  unfold spread mean
  linear_combination (1/12) * sq_nonneg (x-y)

def shared (T : Finset ℕ) (v : ℕ → ℝ) (k n : ℕ) :=
  ∑ i ∈ T, v i * flag i k n

variable (L : Type) [Field L] [NumberField L] {M : ℕ}

theorem suffix (T : Finset ℕ) (v : ℕ → ℝ) (k : ℕ) (hs : ∀ i ∈ T, i < M) :
    (∑ i ∈ T, v i * deficit L i k) =
      baseline M (shared T v k) - splitMass L M (shared T v k) := by
  rw [baseline,splitMass,mul_sum,← sum_sub_distrib]
  simp only [shared,sum_mul,mul_sum,← sum_sub_distrib]
  rw [sum_comm (s := range M)]
  refine sum_congr rfl fun i hi => ?_
  rw [expand L k (hs i hi),mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def weighted (M : ℕ) (T : Finset ℕ) (v : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ range M, step k * shared T v k n

theorem cells (T : Finset ℕ) (v : ℕ → ℝ) (hs : ∀ i ∈ T, 3 ≤ i ∧ i < M) :
    (∑ i ∈ T, v i * centeredSplitPrimeCellScore L i) =
      baseline M (weighted M T v) - splitMass L M (weighted M T v) := by
  rw [common_eq L T v (M := M) (fun i hi => ⟨(hs i hi).1,(hs i hi).2.le⟩)]
  simp_rw [suffix L T v (M := M) _ (fun i hi => (hs i hi).2)]
  simp only [baseline,splitMass,weighted,mul_sum,sum_mul,mul_sub,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

variable (A B C : Type) [Field A] [NumberField A] [Field B] [NumberField B]
  [Field C] [NumberField C]

theorem prime_bound (M : ℕ) (w : ℕ → ℝ) :
    lower (splitMass A M w) (splitMass B M w) (splitMass C M w) ≤
      max (max (splitMass A M w) (splitMass B M w)) (splitMass C M w) :=
  lower_le _ _ _ _ ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)

/-- A pair mixed before taking positive parts controls the variance test
for every fractional mask on the same window. -/
theorem certificate (T : Finset ℕ) (h t : ℕ → ℝ) (hs : ∀ i ∈ T, 3 ≤ i ∧ i < M)
    (ht : ∀ i ∈ T, 0 ≤ t i ∧ t i ≤ h i) :
    let w := weighted M T t
    baseline M w - lower (splitMass A M w) (splitMass B M w) (splitMass C M w) ≤
      ∑ i ∈ T, h i * max ((centeredSplitPrimeCellScore A i +
        centeredSplitPrimeCellScore B i)/2) 0 := by
  dsimp only
  have he : (∑ i ∈ T, t i * ((centeredSplitPrimeCellScore A i +
        centeredSplitPrimeCellScore B i)/2)) ≤
      ∑ i ∈ T, h i * max ((centeredSplitPrimeCellScore A i +
        centeredSplitPrimeCellScore B i)/2) 0 :=
    sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (le_max_left _ 0)
      (ht i hi).1).trans (mul_le_mul_of_nonneg_right (ht i hi).2 (le_max_right _ _))
  simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib] at he
  rw [cells A T t hs,cells B T t hs] at he
  have scalar (x y z b : ℝ) : b - lower x y z ≤ ((b-x)+(b-y))/2 := by
    linarith only [pair_le x y z]
  exact (scalar _ _ _ _).trans he

#print axioms lower_le
#print axioms pair_le
#print axioms suffix
#print axioms cells
#print axioms prime_bound
#print axioms certificate
end GreenPrimeVariance
