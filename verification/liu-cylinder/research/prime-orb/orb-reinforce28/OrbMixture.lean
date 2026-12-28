import OrbRows

/-! Split and derived weights. The two coefficients below apply to
regular characters. In the unramified case the same identity applies
at every power of the prime by replacing the Frobenius by that power. -/
noncomputable section
namespace PrimeOrb.Mixture
open ClassRows
set_option maxHeartbeats 900000

def base (r d t : ℝ) := r * (1-t) / (d*(r-1))
def top (r d t : ℝ) := (r*t-1) / (d*(r-1))
def order (r d t m n : ℝ) := base r d t * m + top r d t * n

variable {r d t : ℝ}

theorem regular (hr : 1 < r) (hd : 0 < d) (t e h : ℝ) :
    t * e + ((1-t)/(r-1)) * (h-e) =
      base r d t * ((d/r)*h) + top r d t * (d*e) := by
  have h₁ : 0 < r := by linarith
  have h₂ : 0 < r-1 := by linarith
  unfold base top
  field_simp
  ring

theorem convex (hr : 1 < r) (hd : 0 < d) (t : ℝ) :
    base r d t + top r d t = 1 / d := by
  have h₂ : 0 < r-1 := by linarith
  unfold base top
  field_simp
  ring

theorem boundary (hr : 1 < r) (hd : 0 < d) (m n : ℝ) :
    order r d (1/r) m n = m / d := by
  have h₁ : 0 < r := by linarith
  have h₂ : 0 < r-1 := by linarith
  unfold order base top
  field_simp
  ring

theorem visible (hr : 1 < r) (hd : 0 < d) (ht : 1/r < t) (hu : t ≤ 1)
    {m n : ℝ} (hm : 0 ≤ m) (hn : 0 < n) : 0 < order r d t m n := by
  have h₁ : 0 < r := by linarith
  have h₂ : 0 < r-1 := by linarith
  have h₃ : 0 < r*t-1 := sub_pos.mpr ((div_lt_iff₀' h₁).mp ht)
  have h₄ := sub_nonneg.mpr hu
  unfold order base top
  positivity

theorem blind (hr : 1 < r) (hd : 0 < d) (m n : ℝ) :
    order r d 0 m n = 0 ↔ n = r*m := by
  have h₂ : 0 < r-1 := by linarith
  unfold order base top
  field_simp
  constructor <;> intro e <;> linarith only [e]

theorem irrational_detect {r m n : ℤ} (hr : 1 < r) (hd : 0 < d)
    (ht : Irrational t) (hn : n ≠ 0) :
    order r d t m n ≠ 0 := by
  have h₀ : 1 < (r:ℝ) := by exact_mod_cast hr
  have h₂ : 0 < (r:ℝ)-1 := by linarith
  intro e
  unfold order base top at e
  field_simp at e
  by_cases eq : n = m
  · subst m
    have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    exact (mul_ne_zero h₂.ne' h) (by linarith only [e])
  apply ht.ne_rational (n-r*m) (r*(n-m))
  push_cast
  rw [eq_div_iff (mul_ne_zero (by linarith : (r:ℝ) ≠ 0)
    (sub_ne_zero.mpr (by exact_mod_cast eq)))]
  linarith only [e]

def positiveRow (j : Tag) : ℝ := turn j - mark j / 3

theorem row_values (j : Tag) :
    positiveRow j = (if j = 0 then 2/3 else if j = 1 then 0 else 1/6) ∧
    0 ≤ positiveRow j ∧ 6 * positiveRow j = 1 + parity j + std j := by
  fin_cases j <;> norm_num [positiveRow,turn,mark,parity,std]

theorem compare (m n : ℝ) :
    order 3 6 0 m (m + 2*n) = (m-n)/6 ∧
    order 3 6 (2/3) m (m + 2*n) = (m+n)/6 := by
  unfold order base top
  constructor <;> ring

#print axioms regular
#print axioms convex
#print axioms boundary
#print axioms visible
#print axioms blind
#print axioms irrational_detect
#print axioms row_values
#print axioms compare
end PrimeOrb.Mixture
