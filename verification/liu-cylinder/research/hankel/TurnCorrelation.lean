import TurnWidth

/-!
The fixed interval family and the closed prime-cylinder planimeter.

An index may be a pair (lag, prime power). The ordinate uses the hinge
with multiplier u^(2k)/p^j and weight w_k u^(-k) log p. The parameter P
is the product of the two row sums. We keep the constant part of the
product of the two means. The only inputs here are finite.
-/

noncomputable section
namespace FieldTarget.CylinderThesis.TurnCorrelation

open TurnPulse TurnResolvent Finset
open FieldTarget.Spire.Second PrimeHorn.Planimeter

def delta (r l m h : ℝ) := r*h-(1+r)*m+l

theorem atom {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (x : ℝ) :
    delta r (max 0 (r*x-1)) (max 0 (x-1)) (max 0 (x/r-1)) = tent r x := by
  have hi : r * max 0 (x/r-1) = max 0 (x-r) := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hr.ne']
  rw [delta, hi, difference hr.le hr1]
  unfold cap
  have he : max 0 (r*x-r) = r * max 0 (x-1) := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero, mul_sub, mul_one]
  rw [he]
  ring

variable {ι : Type*}

def raw (S : Finset ι) (w z : ι → ℝ) (X : ℝ) : ℝ :=
  ∑ i ∈ S, w i * max 0 (X*z i-1)

theorem row (S : Finset ι) (w z : ι → ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (X : ℝ) :
    delta r (raw S w z (r*X)) (raw S w z X) (raw S w z (X/r)) =
      ∑ i ∈ S, w i * tent r (X*z i) := by
  unfold delta raw
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← atom hr hr1, mul_assoc r X, div_mul_eq_mul_div]
  unfold delta
  ring

/-- The inputs are Y, log Y and sqrt Y at each of the three vertices. -/
def correction (P b q Y L h : ℝ) :=
  -P/6*(Y-1)*L + 2*(b*(1-q^2)/6)*P*h/(1-q)^2

theorem mean {q : ℝ} (hq : 0 < q) (hl : q < 1) (P b L h : ℝ) :
    delta (q^2)
      (correction P b q (q^2*h^2) (L-b) (q*h))
      (correction P b q (h^2) L h)
      (correction P b q (h^2/q^2) (L+b) (h/q)) =
    -(b*(1-q^2)/6)*P*(h+1)^2 := by
  have hn : 0 < 1-q := sub_pos.mpr hl
  unfold delta correction
  field_simp
  ring

def vertices (R l m h : ℝ) : Path :=
  fun j => if j=0 then (1,l) else if j=1 then (R,m) else (R^2,h)

theorem triangle {r : ℝ} (hr : 0 < r) (l m h : ℝ) :
    2*closedArea (vertices (1/r) l m h) 2 =
      (1/r)*(1/r-1)*delta r l m h := by
  norm_num [vertices,closedArea,sum_range_succ,edge,delta]
  field_simp
  ring

def profile (S : Finset ι) (w z : ι → ℝ) (P b q L h : ℝ) :=
  vertices (1/q^2)
    (raw S w z (q^2*h^2) + correction P b q (q^2*h^2) (L-b) (q*h))
    (raw S w z (h^2) + correction P b q (h^2) L h)
    (raw S w z (h^2/q^2) + correction P b q (h^2/q^2) (L+b) (h/q))

def signed (S : Finset ι) (w z : ι → ℝ) (P b q h : ℝ) :=
  (∑ i ∈ S, w i * tent (q^2) (h^2*z i))/h - (b*(1-q^2)/6)*P*(h+2+1/h)

theorem exact_area (S : Finset ι) (w z : ι → ℝ) {q : ℝ} (hq : 0 < q) (hl : q < 1)
    (P b L h : ℝ) (hh : 0 < h) :
    2*closedArea (profile S w z P b q L h) 2 =
      (1/q^2)*(1/q^2-1)*h*signed S w z P b q h := by
  have add (r a b c d e f : ℝ) :
      delta r (a+b) (c+d) (e+f) = delta r a c e + delta r b d f := by
    unfold delta
    ring
  rw [profile, triangle (by positivity), add, row S w z (by positivity) (by nlinarith),
    mean hq hl, signed]
  field_simp
  ring

theorem paint (S : Finset ι) (w z : ι → ℝ) {q : ℝ} (hq : 0 < q) (hl : q < 1)
    (P b L h : ℝ) (hh : 0 < h) :
    loop (profile S w z P b q L h) 2 =
      jet 1 0 ⟨energy (profile S w z P b q L h) 2 / 2,
        (1/q^2)*(1/q^2-1)*h*signed S w z P b q h,0,0⟩ := by
  rw [planimeter, coeff, ← exact_area S w z hq hl P b L h hh]

#print axioms atom
#print axioms row
#print axioms mean
#print axioms triangle
#print axioms exact_area
#print axioms paint

end FieldTarget.CylinderThesis.TurnCorrelation
