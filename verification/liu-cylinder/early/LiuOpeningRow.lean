import LiuOriginalProbe
import LiuAverageResidue

/-! Liu pp. 25–29 and 41–44. Use the original Dottie reading on
the fixed-width kernel and distinguish the two analytic orders. -/
noncomputable section
namespace FieldTarget.RingPaint.Opening
open Finset LiuPrime LiuDifference Spire Probes Filter Topology
open scoped Classical

/-- A and B are the two heights *after* weighting at their starts.
E is P−M at A=B=1. D is the diagonal bound plus the self-term in M. -/
def slack (C self E A B : ℝ) :=
  C*(A^2+B^2) - (A*B*(E+2*self)-self*(A^2+B^2))

theorem two_intervals (C self E : ℝ) (h : 0 ≤ C + self) :
    (∀ A B : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ slack C self E A B) ↔ E ≤ 2*C := by
  constructor
  · intro hh
    have h1 := hh 1 1 zero_le_one zero_le_one
    unfold slack at h1
    linarith
  · intro he A B hA hB
    have e : slack C self E A B = (C+self)*(A-B)^2 + A*B*(2*C-E) := by
      unfold slack
      ring
    rw [e]
    exact add_nonneg (mul_nonneg h (sq_nonneg _))
      (mul_nonneg (mul_nonneg hA hB) (sub_nonneg.mpr he))

variable {G : Type} [Fintype G] [One G] [DecidableEq G]
def test (f : G → ℝ) := (∑ c, f c) - theta*f 1

theorem identity_tag (f : G → ℝ) :
    test f = (1-theta)*(painted f).fst.snd + theta*(pairs (tag f 1)-pairs f)/2 := by
  have h := recover f 1
  have a : (painted f).fst.snd = ∑ c, f c := by rw [painted,product_formula]; rfl
  unfold test
  rw [← h, a]
  ring

theorem one_sided (f : G → ℝ) {C : ℝ} (h : ∀ c, f c ≤ C) :
    test f ≤ ((Fintype.card G:ℝ)-theta)*C := by
  have e : test f = ∑ c, (1 - if c=1 then theta else 0)*f c := by
    simp [test,sub_mul,sum_sub_distrib,ite_mul]
  rw [e]
  calc
    _ ≤ ∑ c : G, (1 - if c=1 then theta else 0)*C := by
      apply sum_le_sum
      intro c _
      refine mul_le_mul_of_nonneg_left (h c) ?_
      split <;> linarith [theta_range.2]
    _ = _ := by simp [← sum_mul,sum_sub_distrib]

variable (K : Type) [Field K] [NumberField K]
def kernel (β v : ℝ) := Real.exp (-|v|/2) * (1-Real.exp (-(max (β-|v|) 0)))
def pulse (β t : ℝ) (p : Nat.Primes) :=
  Real.log p.val / Real.sqrt p.val * kernel β (t-Real.log p.val)

/-- Same marked reading for any finite window. -/
def signal (L : H) (x R : ℝ) (P : Finset Nat.Primes) (u : Nat.Primes → ℝ) :=
  crossRead P u (fun p =>
    let m := read L x R (Split K p)
    (m.1 + (1-theta)*m.2)/R)

theorem unweight (L : H) (x R : ℝ) (hR : R ≠ 0) (P : Finset Nat.Primes)
    (u : Nat.Primes → ℝ) :
    signal K L x R P u - center K = discrepancy K P u := by
  unfold signal
  rw [paired]
  have e : (∑ p ∈ P, u p * (( (read L x R (Split K p)).1 +
      (1-theta)*(read L x R (Split K p)).2)/R)) = total P u - theta*splitMass K P u := by
    rw [total,splitMass,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    rw [from_mark K L x hR p]
    unfold factor
    split <;> ring
  rw [e]
  unfold center discrepancy
  ring

theorem fixed_width (L : H) (x R : ℝ) (hR : R ≠ 0) (P : Finset Nat.Primes)
    (β t M : ℝ) (hM : M ≠ 0) :
    signal K L x R P (pulse β t) - M*center K =
      M*discrepancy K P (fun p => pulse β t p / M) := by
  rw [← unweight K L x R hR, mul_sub,signal,signal,paired,paired,mul_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  field_simp

/-- The normalized Gaussian mesh uses precisely the same pre-weight tag. -/
theorem gaussian_window (L : H) (x R : ℝ) (hR : R ≠ 0) (P : Finset Nat.Primes)
    (δ T : ℝ) (i : ℕ) :
    signal K L x R P (term δ T i) = crossRead P (term δ T i) (factor K) :=
  by
    have a := unweight K L x R hR P (term δ T i)
    have b := prime_eq K δ T i P
    linarith

/-- Conditional analytic step. F is the continuous remainder after
isolating the two logarithmic derivatives. -/
theorem no_hidden_zero {f g F : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0) {S : Set ℂ} {z : ℂ}
    (hz : ∃ᶠ w in 𝓝[≠] z, w ∈ S) (hF : ContinuousWithinAt F S z)
    {d : ℕ} (hd : d ≠ 0)
    (he : ∀ w ∈ S, F w * f w * g w +
      (d:ℂ)*deriv f w*g w + (-(theta:ℂ))*deriv g w*f w = 0) :
    f z ≠ 0 ∧ g z ≠ 0 := by
  obtain ⟨m,n,hf',hg',h⟩ := LiuAverage.order_constraint hf hg hf0 hg0 hz hF he
  have hm : (m:ℂ)*(d:ℂ) = (theta:ℂ)*(n:ℂ) := by linear_combination h
  obtain ⟨a,b⟩ := LiuAverage.split_orders hd hm
  exact ⟨hf'.mp a,hg'.mp b⟩
end FieldTarget.RingPaint.Opening
end
open FieldTarget.RingPaint.Opening
#print axioms two_intervals
#print axioms identity_tag
#print axioms one_sided
#print axioms unweight
#print axioms fixed_width
#print axioms gaussian_window
#print axioms no_hidden_zero
