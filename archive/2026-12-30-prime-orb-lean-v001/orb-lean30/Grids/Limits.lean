import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Filter
namespace OrbContinuous.AllStarts

abbrev Reading := ℝ → ℝ → ℝ

/-- Uniform upper error in (292), allowing a fixed main coefficient c.
The sign is retained. The threshold for x precedes the choice of y. -/
def Upper (f : Reading) (c : ℝ := 0) : Prop :=
  ∀ ε > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
    x ^ ((17:ℝ)/30 + ε) ≤ y → y ≤ x → f x y ≤ (c + δ)*y

def half (f : Reading) : Reading := fun x y => f (x/2) (y/2)

variable {f g k : Reading} {c d : ℝ}

theorem Upper.mono (h : Upper f c) (le : ∀ x y, 0 < y → g x y ≤ f x y) :
    Upper g c := by
  intro ε he δ hd
  filter_upwards [h ε he δ hd, eventually_gt_atTop (0:ℝ)] with x hx hx0
  intro y low high
  exact (le x y (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) low)).trans (hx y low high)

theorem Upper.add (hf : Upper f c) (hg : Upper g d) :
    Upper (fun x y => f x y + g x y) (c+d) := by
  intro ε he δ hd
  filter_upwards [hf ε he (δ/2) (by positivity), hg ε he (δ/2) (by positivity)] with x hx hy
  intro y low high
  linarith [hx y low high, hy y low high]

theorem Upper.halve (hf : Upper f c) : Upper (half f) (c/2) := by
  intro ε he δ hd
  have hh : 0 < ε/2 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hf (ε/2) hh (2*δ) (by positivity))
  filter_upwards [eventually_ge_atTop (2*M), eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop ((2:ℝ)^((ε/2)⁻¹))] with x hm hx hpow
  intro y low high
  have ha : (2:ℝ) ≤ x^(ε/2) := by
    have h := Real.rpow_le_rpow (by positivity) hpow hh.le
    rwa [Real.rpow_inv_rpow (by norm_num) hh.ne'] at h
  have hb : (x/2)^((17:ℝ)/30 + ε/2) ≤ y/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
    refine le_trans ?_ low
    calc
      _ ≤ x^((17:ℝ)/30 + ε/2) * x^(ε/2) := by
        exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
          ha (by norm_num) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  unfold half
  linarith [hM (x/2) (by linarith) (y/2) hb (by linarith)]

/-- Repeated contraction takes the uniform upper limit at each fixed
depth, and then drives the residual coefficient to zero. -/
theorem contract (hf : Upper f 1) (hd : Upper (fun x y => f x y - half f x y) 0) :
    Upper f 0 := by
  have step (n : ℕ) : Upper f ((1/2:ℝ)^n) := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [pow_succ, ← div_eq_mul_one_div, ← zero_add (((1/2:ℝ)^n)/2)]
      exact (hd.add ih.halve).mono (by intro x y _; linarith)
  intro ε he δ hδ
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ/2 by positivity)
    (by norm_num : (1/2:ℝ) < 1)
  filter_upwards [step n ε he (δ/2) (by positivity), eventually_gt_atTop (0:ℝ)] with x hx hx0
  intro y low high
  have hy := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) low
  exact (hx y low high).trans (mul_le_mul_of_nonneg_right (by linarith) hy.le)

def mass (E : ℝ → ℝ) : Reading := fun x y => E (x+y) - E x
def P (E Z : ℝ → ℝ) : Reading := fun x y => 2*(mass E x y + mass Z x y) - y
def D (E Z : ℝ → ℝ) : Reading := fun x y => 2*mass E x y - mass Z x y
def splitErr (E : ℝ → ℝ) : Reading := fun x y => 6*mass E x y - y
def shell (E Z : ℝ → ℝ) (t : ℝ) := (Z t - 2*E t) - (Z (t/2) - 2*E (t/2))
def signErr (E Z : ℝ → ℝ) : Reading := fun x y => shell E Z x - shell E Z (x+y)
def magnitude (f : Reading) : Reading := fun x y => |f x y|

variable (E Z : ℝ → ℝ)
theorem diff (x y : ℝ) : signErr E Z x y = D E Z x y - half (D E Z) x y := by
  simp only [signErr, shell, D, half, mass, add_div]
  ring

theorem base (hE : Monotone E) (hZ : Monotone Z) (hp : Upper (magnitude (P E Z)) 0) :
    Upper (magnitude (D E Z)) 1 := by
  intro ε he δ hd
  filter_upwards [hp ε he δ hd, eventually_gt_atTop (0:ℝ)] with x hx hx0
  intro y low high
  have hy := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) low
  have he' : 0 ≤ mass E x y := sub_nonneg.mpr (hE (le_add_of_nonneg_right hy.le))
  have hz' : 0 ≤ mass Z x y := sub_nonneg.mpr (hZ (le_add_of_nonneg_right hy.le))
  have hb := (le_abs_self (P E Z x y)).trans (hx y low high)
  unfold P at hb
  unfold magnitude D
  rw [abs_le]
  constructor <;> linarith

theorem Upper.plus (hf : Upper f 0) (hg : Upper g 0) :
    Upper (fun x y => f x y + g x y) 0 := by simpa using hf.add hg

/-- Proposition 65.2, first assertion, given the quadratic field estimate.
Only the upper estimate on the signed shell difference is assumed. -/
theorem one_sided (hE : Monotone E) (hZ : Monotone Z) (hp : Upper (magnitude (P E Z)) 0)
    (hs : Upper (signErr E Z) 0) : Upper (splitErr E) 0 := by
  have hD : Upper (D E Z) 0 := contract
    ((base E Z hE hZ hp).mono (fun x y _ => le_abs_self _))
    (hs.mono (fun x y _ => (diff E Z x y).symm.le))
  refine (hp.plus (hD.plus hD)).mono ?_
  intro x y _
  have h := le_abs_self (P E Z x y)
  unfold P at h
  simp only [magnitude, P, splitErr, D]
  linarith

/-- Proposition 65.2, absolute equivalence on the same actual range. -/
theorem absolute_iff (hE : Monotone E) (hZ : Monotone Z) (hp : Upper (magnitude (P E Z)) 0) :
    Upper (magnitude (signErr E Z)) 0 ↔ Upper (magnitude (splitErr E)) 0 := by
  constructor
  · intro hs
    have hD : Upper (magnitude (D E Z)) 0 := by
      apply contract (base E Z hE hZ hp)
      refine hs.mono ?_
      intro x y _
      simp only [half, magnitude, diff]
      exact abs_sub_abs_le_abs_sub _ _
    refine (hp.plus (hD.plus hD)).mono ?_
    intro x y _
    have hi : splitErr E x y = P E Z x y + (D E Z x y + D E Z x y) := by
      unfold splitErr P D; ring
    simp only [magnitude, hi]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  · intro ha
    have hD : Upper (magnitude (D E Z)) 0 := by
      refine (ha.plus hp).mono ?_
      intro x y _
      have hi : D E Z x y + D E Z x y = splitErr E x y - P E Z x y := by
        unfold D splitErr P; ring
      have hb := abs_sub_le (splitErr E x y) 0 (P E Z x y)
      rw [← hi, sub_zero, zero_sub, abs_neg] at hb
      unfold magnitude
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2, abs_nonneg (splitErr E x y),
        abs_nonneg (P E Z x y)]
    have hh : Upper (half (magnitude (D E Z))) 0 := by simpa using hD.halve
    refine (hD.plus hh).mono ?_
    intro x y _
    simp only [magnitude, diff, half]
    exact abs_sub _ _

#print axioms Upper.halve
#print axioms contract
#print axioms diff
#print axioms base
#print axioms one_sided
#print axioms absolute_iff

/-- Proposition 65.1 for all starting points with the stated fixed slack. -/
theorem minimum (hp : Upper (magnitude (P E Z)) 0) :
    Upper (fun x y => min (6 * mass E x y) (3 * mass Z x y) - y) 0 := by
  refine hp.mono ?_
  intro x y _
  have h := le_abs_self (P E Z x y)
  unfold P at h
  unfold magnitude P
  rcases le_total (6 * mass E x y) (3 * mass Z x y) with h'|h'
  · rw [min_eq_left h']; linarith
  · rw [min_eq_right h']; linarith

def width (N : ℕ) : Reading := fun x y =>
  mass E (x/2^N) (y/2^N) + mass Z (x/2^N) (y/2^N)

/-- The width at each fixed depth even has a two-sided asymptotic. -/
theorem fixed_depth (hp : Upper (magnitude (P E Z)) 0) (N : ℕ) :
    Upper (magnitude (fun x y => width E Z N x y - y / 2^(N+1))) 0 := by
  induction N with
  | zero =>
    refine hp.mono ?_
    intro x y _
    simp only [width, magnitude, P, pow_zero, div_one]
    rw [abs_le]
    have h := abs_le.mp (le_refl |2*(mass E x y + mass Z x y)-y|)
    constructor <;> linarith [h.1, h.2, abs_nonneg (2*(mass E x y + mass Z x y)-y)]
  | succ n ih =>
    have hh := ih.halve
    rw [zero_div] at hh
    refine hh.mono ?_
    intro x y _
    have ht (a : ℝ) (m : ℕ) : a / 2^(m+1) = (a/2) / 2^m := by
      rw [pow_succ', div_mul_eq_div_div]
    simp only [half, magnitude, width]
    rw [ht x n, ht y n, ht y (n+1)]

#print axioms minimum
#print axioms fixed_depth
end OrbContinuous.AllStarts

