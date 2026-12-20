import TurnPaint

/-!
One full turn on either argument of a pair reading. The summation
lemma below treats both variables independently and keeps every
boundary term. All powers used in the stack are nonnegative for q ≥ 0.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnStack
open Finset Filter Topology TurnDifference
open FieldTarget.Spire.Second PrimeHorn.Planimeter

def stencil (q l m r : ℝ) : ℝ := (1+q^2)*m-q*(l+r)

/-- The two exponentials in the main term cancel separately. -/
theorem cancel (q l m r y z : ℝ) (hq : q ≠ 0) :
    stencil q (l-(q*y+z/q)) (m-(y+z)) (r-(y/q+q*z)) =
      stencil q l m r := by
  unfold stencil
  field_simp
  ring

/-- Evaluate the old triangle at 1 after rescaling the horizontal axis.
The three unnormalized inputs are at X/8, X and 8X, and h = √X. -/
theorem triangle (q h y z : ℝ) (f : ℕ → ℝ) (hq : q^2 = 1/8) (hh : h ≠ 0) :
    value f 1 = h * stencil q (f 1 / (q*h)-(q*y+z/q))
      (f 8 / h-(y+z)) (q*f 64 / h-(y/q+q*z)) := by
  have h0 : q ≠ 0 := by intro he; rw [he] at hq; norm_num at hq
  rw [cancel _ _ _ _ _ _ h0]
  norm_num [stencil,value]
  field_simp
  linear_combination (f 64 - f 8)*8*hq

/-- The existing second coefficient records each filtered pair. -/
theorem quaternion (q h y z : ℝ) (f : ℕ → ℝ) (hq : q^2 = 1/8) (hh : h ≠ 0) :
    loop (points f 1) 2 =
      jet 1 0 ⟨energy (points f 1) 2 / 2,
        -56*(h * stencil q (f 1 / (q*h)-(q*y+z/q))
          (f 8 / h-(y+z)) (q*f 64 / h-(y/q+q*z))),0,0⟩ := by
  rw [paint, triangle q h y z f hq hh]
  simp

/-- A first difference with the same scale as the next translated copy. -/
theorem telescope (q : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ range n, q^a*(f a - q*f (a+1)) = f 0 - q^n*f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring

/-- Translation by one turn in either of the two variables. -/
def mixed (q : ℝ) (K : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  (K a b - q*K a (b+1)) - q*(K (a+1) b - q*K (a+1) (b+1))

theorem stationary (q : ℝ) (K : ℕ → ℕ → ℝ) (a b : ℕ)
    (hs : K (a+1) (b+1) = K a b) :
    mixed q K a b = stencil q (K (a+1) b) (K a b) (K a (b+1)) := by
  rw [mixed,hs,stencil]
  ring

def stack (q : ℝ) (J : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ range n, ∑ b ∈ range n, q^a*q^b*J a b

theorem boundary (q : ℝ) (K : ℕ → ℕ → ℝ) (n : ℕ) :
    stack q (mixed q K) n =
      K 0 0 - q^n*(K n 0 + K 0 n) + (q^n)^2*K n n := by
  have row (a : ℕ) :
      (∑ b ∈ range n, q^a*q^b*mixed q K a b) =
        q^a*((K a 0 - q^n*K a n) - q*(K (a+1) 0 - q^n*K (a+1) n)) := by
    rw [← telescope q (K a) n,← telescope q (K (a+1)) n,
          mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun b _ => by unfold mixed; ring
  unfold stack
  simp_rw [row]
  rw [telescope q (fun a => K a 0 - q^n*K a n)]
  ring

/-- Only decay after multiplication by q^n is required at the far end. -/
theorem recover (q : ℝ) (K : ℕ → ℕ → ℝ) (hq : 0 < q) (h1 : q < 1)
    (hd : ∀ n, K n n = K 0 0)
    (hfar : Tendsto (fun n => q^n*(K n 0 + K 0 n)) atTop (𝓝 0)) :
    Tendsto (stack q (mixed q K)) atTop (𝓝 (K 0 0)) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1
  have h := (tendsto_const_nhds (x:=K 0 0) |>.sub hfar).add
    ((ht.pow 2).mul_const (K 0 0))
  simp only [sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,add_zero] at h
  exact h.congr fun n => by simp only [boundary,hd]

end FieldTarget.CylinderThesis.TurnStack

namespace FieldTarget.CylinderThesis.TurnStack
#print axioms cancel
#print axioms triangle
#print axioms quaternion
#print axioms stationary
#print axioms boundary
#print axioms recover
end FieldTarget.CylinderThesis.TurnStack
