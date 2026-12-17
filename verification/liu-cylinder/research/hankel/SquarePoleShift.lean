import SquareFreshSeries
import SquareUnitBound

/-! Add a high monomial to vary the contribution of the pole. The
limiting change is a multiple of (1, 1/2, 1/4) on the first three
readings. The proof uses the previously established arithmetic limit. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.PoleShift
open Finset Filter Topology ArtinPrimitiveRootsConjecture
open EndpointReview SpectralReview

def one : ℕ → ℝ := fun _ => 1

def bump (N : ℕ) (p : ℕ → ℝ) (t : ℝ) (n : ℕ) :=
  keep N p + (t * 2^n) • pad n one

def value (N : ℕ) (p : ℕ → ℝ) := ∑ i ∈ range N, p i * (1/2:ℝ)^i

theorem polar_one (b : ℕ → ℂ) (N : ℕ) (p : ℕ → ℝ) (n m : ℕ) (hn : N ≤ n) :
    polar b (n+1) (keep N p) (pad n one) m =
      ∑ i ∈ range N, (2*p i) * Q (9/4) b 1 one (n+(m+i)) := by
  have h0 (i : ℕ) (hi : i ∈ range n) : pad n one i = 0 := ite_eq_left (mem_range.mp hi)
  have h1 : pad n one n = 1 := by simp [pad,one]
  have h2 : keep N p n = 0 := ite_eq_right (not_lt.mpr hn)
  unfold polar
  rw [sum_range_succ]
  simp only [h1,h2,zero_mul,one_mul,zero_add]
  rw [sum_range_succ]
  simp only [h2,zero_mul,add_zero]
  rw [← sum_add_distrib]
  have hs : range N ⊆ range n := range_mono hn
  trans ∑ i ∈ range n, (2*keep N p i) * Q (9/4) b 1 one (n+(m+i))
  · refine sum_congr rfl fun i hi => ?_
    rw [sum_range_succ]
    simp only [h0 i hi,zero_mul,add_zero,h1,mul_one]
    rw [sum_eq_zero (fun j hj => by rw [h0 j hj]; ring)]
    simp only [Q_real,range_one,sum_singleton,one,mul_one,one_mul,add_zero,zero_add,
      show m+i+n=n+(m+i) by omega,show m+n+i=n+(m+i) by omega]
    ring
  · rw [← sum_subset hs (f:=fun i => 2*keep N p i * Q (9/4) b 1 one (n+(m+i)))
        (fun i _ hi => by simp [keep,show ¬ i < N by simpa using hi])]
    exact sum_congr rfl fun i hi => by rw [show keep N p i = p i by simp [keep,mem_range.mp hi]]

variable (K : Type) [Field K] [NumberField K]

theorem mono_limit (k : ℕ) :
    Tendsto (fun n : ℕ => 2^n * Q (9/4) (arithmetic K) 1 one (n+k)) atTop
      (𝓝 ((1/2:ℝ)^k/16)) := by
  have ht := tendsto_add_atTop_nat k
  have h := ((arithmetic_limit K 1 one).comp ht).mul_const ((1/2:ℝ)^k)
  convert h using 1
  · funext n
    dsimp only [Function.comp_def]
    rw [pow_add]
    have he : (2:ℝ)^k * (1/2)^k = 1 := by rw [← mul_pow]; norm_num
    linear_combination -(2:ℝ)^n * Q (9/4) (arithmetic K) 1 one (n+k) * he
  · simp [read,one]
    ring

theorem cross_limit (N : ℕ) (p : ℕ → ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ => 2^n * polar (arithmetic K) (n+1) (keep N p) (pad n one) m)
      atTop (𝓝 (2 * value N p * (1/2:ℝ)^m / 16)) := by
  have h := tendsto_finsetSum (range N) fun i _ => (mono_limit K (m+i)).const_mul (2*p i)
  have e : ∑ i ∈ range N, 2*p i * ((1/2:ℝ)^(m+i)/16) =
      2 * value N p * (1/2:ℝ)^m / 16 := by
    simp only [value,mul_sum,sum_mul,sum_div]
    exact sum_congr rfl fun i _ => by rw [pow_add]; ring
  rw [← e]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [polar_one _ _ _ _ _ hn,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem bump_limit (N : ℕ) (p : ℕ → ℝ) (t : ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ => Q (9/4) (arithmetic K) (n+1) (bump N p t n) m) atTop
      (𝓝 (Q (9/4) (arithmetic K) N p m +
          (2*value N p*t + t^2)/16 * (1/2)^m)) := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have h := (((cross_limit K N p m).mul_const t).const_add
    (Q (9/4) (arithmetic K) N p m)).add (((mono_limit K m).comp ht).mul_const (t^2))
  convert h.congr' (f₂ := fun n : ℕ => Q (9/4) (arithmetic K) (n+1) (bump N p t n) m) ?_ using 1
  · congr 1; ring
  · filter_upwards [eventually_ge_atTop N] with n hn
    rw [bump,blend,extend _ (show N ≤ n+1 by omega)]
    dsimp only [Function.comp_def]
    rw [show Q (9/4) (arithmetic K) (n+1) (pad n one) m =
      Q (9/4) (arithmetic K) 1 one (2*n+m) by rw [Q,padded,add_comm m];rfl,
      show 2*n = n+n by omega, pow_add]
    ring

theorem shifted_limit (N : ℕ) (p : ℕ → ℝ) (u : ℝ) (hu : 0 ≤ u) :
    ∃ t : ℝ, ∀ m : ℕ,
      Tendsto (fun n : ℕ => Q (9/4) (arithmetic K) (n+1) (bump N p t n) m) atTop
        (𝓝 (Q (9/4) (arithmetic K) N p m + u * (1/2)^m)) := by
  let t := Real.sqrt ((value N p)^2+16*u) - value N p
  have e : (2*value N p*t + t^2)/16 = u := by
    unfold t
    linear_combination Real.sq_sqrt (show 0 ≤ (value N p)^2+16*u by positivity) / 16
  refine ⟨t, fun m => ?_⟩
  simpa only [e] using bump_limit K N p t m

#print axioms shifted_limit
end FieldTarget.NewtonReview.SquareTest.PoleShift
end
