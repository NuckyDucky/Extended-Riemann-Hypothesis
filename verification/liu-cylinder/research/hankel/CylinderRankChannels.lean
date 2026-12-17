import CylinderRankAlternating
import CylinderRankUniform

/-! Two nonnegative sums of full Newton moments, evaluated at the
same real centre chosen for every subset. For the odd primes the
odd indices contribute positively, the even indices negatively. -/
noncomputable section
namespace FieldTarget.RankPaint
open Newton Finset
open scoped Classical

variable (L : Type) [Field L] [NumberField L]

def magnitude (a : ℝ) (t W : ℕ) (p : Nat.Primes) (k : ℕ) :=
  |(basisAt t W p).coeff k| * ((momentOrder t k).factorial:ℝ) *
    b L a (momentOrder t k) / (amplitude a t p)^2

def half (odd : Bool) (a : ℝ) (t W : ℕ) (p : Nat.Primes) :=
  ∑ k ∈ range ((basisAt t W p).natDegree+1),
    if (Odd k ↔ odd = true) then magnitude L a t W p k else 0

def channel (odd : Bool) (t : ℕ) (S : Finset ℕ) (U V : ℝ) :=
  ∑ p ∈ primes V, half L odd (focus L t U V) t (topIndex V) p * kernel S U V p

theorem channel_nonneg (odd : Bool) (t : ℕ) (S : Finset ℕ) (U V : ℝ) :
    0 ≤ channel L odd t S U V := by
  have h : 1 < focus L t U V := by linarith [focus_ge L t U V]
  refine sum_nonneg fun p _ => mul_nonneg (sum_nonneg fun k _ => ?_) (kernel_nonneg _ _ _ _)
  split
  · have hb : 0 ≤ b L (focus L t U V) (momentOrder t k) := by
      rw [← (prime_moment L h _).tsum_eq]
      exact tsum_nonneg fun v => mul_nonneg (mass_pos L _ _)
        (div_nonneg (pow_nonneg (rate_pos L v) _) (Nat.cast_nonneg _))
    unfold magnitude; positivity
  · exact le_rfl

theorem halves (a : ℝ) {t W : ℕ} (ht : 0 < t) {p : Nat.Primes} (hp : p.val ≤ W)
    (ho : Odd p.val) :
    estimate L a t W p = half L true a t W p - half L false a t W p := by
  rw [estimate,eulerRead,Finset.sum_div,half,half,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [odd_coeff ht hp ho k]
  by_cases h : Odd k <;> simp [h,magnitude,neg_div]

theorem lower_eq {t : ℕ} (ht : 0 < t) {U V : ℝ} (hu : 4 ≤ U)
    {S : Finset ℕ} (hs : S ⊆ cells U V) :
    lower L t S U V = channel L true t S U V - channel L false t S U V := by
  rw [lower,channel,channel,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rcases odd_or_zero hu hs p with ho|hz
  · rw [halves L _ ht (below_top hp) ho,sub_mul]
  · simp [hz]

theorem comparison {t : ℕ} (ht : 0 < t) {U V : ℝ} (hu : 4 ≤ U)
    {S : Finset ℕ} (hs : S ⊆ cells U V) :
    channel L true t S U V ≤ channel L false t S U V + target L S U V ∧
    channel L false t S U V + target L S U V < channel L true t S U V + 1 := by
  have hh := subset_error L ht hu hs
  rw [lower_eq L ht hu hs] at hh
  constructor <;> linarith only [hh.1,hh.2]

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms channel_nonneg
#print axioms comparison
