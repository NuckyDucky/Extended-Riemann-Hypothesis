import DottieMarks
import LiuAverage

/-! Paint each prime first, on one of two perpendicular radii of a
fixed circle. Both complex shadows agree. The tagged log-length channels
record nonsplit and split mass under the actual Gaussian weights. -/
noncomputable section
namespace FieldTarget.RingPaint
open Spire LiuDifference LiuPrime LiuAverage Real Filter Topology NumberField
open scoped Classical

def choosePoint (x R : ℝ) (s : Prop) : H × H :=
  if s then (first x 0 R,second x 0 R) else (first x R 0,second x R 0)

theorem same_shadow (x R : ℝ) (s : Prop) :
    flatten (choosePoint x R s) = flatten (choosePoint x R True) := by
  unfold choosePoint
  split_ifs <;> rfl

theorem live_points {r : ℝ} (hr : r ∈ Set.Ioo (π/4) (π/2)) (s : Prop) :
    let x := (level r)⁻¹ * rise r
    let R := (level r)⁻¹ * √(r^2 - rise r^2)
    0 < R ∧ step (param (level r)) (choosePoint x R s) = choosePoint x R s := by
  have hp : 0 < r := by linarith [hr.1,pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [hr.2,pi_pos])
  have hy : 0 < level r := by unfold level; positivity
  have ha := radius_pos hr
  refine ⟨mul_pos (inv_pos.mpr hy) (sqrt_pos.mpr ha),?_⟩
  unfold choosePoint
  split
  · simpa [point,first,second] using
      (fixed hr 0 (√(r^2-rise r^2)) (by simp [sq_sqrt ha.le]))
  · simpa [point,first,second] using
      (fixed hr (√(r^2-rise r^2)) 0 (by simp [sq_sqrt ha.le]))

/-- The ordered dual coefficients are read before any Gaussian weight. -/
def read (L : H) (x R : ℝ) (s : Prop) : ℝ × ℝ :=
  let w := tagged L (choosePoint x R s)
  (w.2.snd.re, -w.1.snd.re)

theorem read_eq (L : H) (x R : ℝ) (s : Prop) :
    read L x R s = if s then (0,R) else (R,0) := by
  obtain ⟨hp,hq⟩ := Prod.mk.inj (tag_signed L (choosePoint x R s))
  simp only [read,hp,hq,neg_neg]
  split <;> simp_all [choosePoint,first,second]

variable (K : Type) [Field K] [NumberField K]

def packet (L : H) (x R : ℝ) (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) : ℝ × ℝ :=
  ∑ p ∈ P, a p • read L x R (Split K p)

omit [NumberField K] in
theorem channels (L : H) (x R : ℝ) (P : Finset Nat.Primes) (a : Nat.Primes → ℝ) :
    packet K L x R P a = (R * nonsplit K P a, R * splitMass K P a) := by
  rw [packet,nonsplit,splitMass,Finset.mul_sum,Finset.mul_sum]
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [read_eq]; split <;> simp [mul_comm]
  · rw [Prod.snd_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [read_eq]; split <;> simp [mul_comm]

def measure (L : H) (x R δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) :=
  let z := packet K L x R P (term δ T i)
  (z.1+(1-theta)*z.2)/R - (1-theta/Module.finrank ℚ K)

theorem exact (L : H) (x : ℝ) {R : ℝ} (hR : R ≠ 0) (δ T : ℝ) (i : ℕ) (P : Finset Nat.Primes) :
    measure K L x R δ T i P = discrepancy K P (term δ T i) := by
  simp only [measure,channels,discrepancy]
  rw [← partition K P (term δ T i)]
  field_simp
  ring

/-- Keep the direction of the one-sided test and all of the original quantifiers. -/
def Test (L : H) (x R : ℝ) : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, ∃ᶠ T : ℝ in atTop,
    ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
    ∃ P : Finset Nat.Primes, support δ T i P ∧
       measure K L x R δ T i P ≤ C * tolerance δ T

theorem same_target (L : H) (x : ℝ) {R : ℝ} (hR : R ≠ 0) :
    Test K L x R ↔ LiuPrime.Test K := by
  rw [← LiuDifference.iff_test K]
  simp only [Test,LiuDifference.Bound,exact K L x hR,support,tolerance]

end FieldTarget.RingPaint
end
#print axioms FieldTarget.RingPaint.live_points
#print axioms FieldTarget.RingPaint.channels
#print axioms FieldTarget.RingPaint.exact
#print axioms FieldTarget.RingPaint.same_target
