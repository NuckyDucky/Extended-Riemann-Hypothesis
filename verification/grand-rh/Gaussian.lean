import Mathlib

/- The phase step of the signed Gaussian argument.
   U = N*t₀, V = N*γ. No Diophantine assumption on the ordinates.
   The analytic explicit formula and limiting estimates are separate. -/
noncomputable section
namespace WordGaussian
open Real

theorem choose (x U V φ : ℝ) (hx : 0 < x) (hu : x ≤ 1/2) :
    ∃ k : ℤ, |(k:ℝ) - U| ≤ π/(2*x) + 1/2 ∧
      ∃ e : ℝ, |e| ≤ 1/2 ∧ cos (2*x*(V-k)) = cos (e+φ) := by
  let y := (2*x*(V-U)-φ)/(2*π)
  let j := round y
  let b := (2*π)*(y-j)/(2*x)
  let k := round (U+b)
  have hj : |y-j| ≤ 1/2 := abs_sub_round y
  have hk : |U+b-k| ≤ 1/2 := abs_sub_round (U+b)
  have hb : |b| ≤ π/(2*x) := by
    unfold b
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
      abs_of_pos (by positivity : 0 < 2*x)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Real.pi_pos]
  refine ⟨k,?_,2*x*(U+b-k),?_,?_⟩
  · rw [show (k:ℝ)-U = b-(U+b-k) by ring]
    exact (abs_sub _ _).trans (add_le_add hb hk)
  · rw [abs_mul,abs_of_pos (by positivity : 0 < 2*x)]
    nlinarith
  · have e : 2*x*(V-k) = (2*x*(U+b-k)+φ) + (j:ℝ)*(2*π) := by
      unfold b
      change 2*x*(V-k) =
        2*x*(U+2*π*((2*x*(V-U)-φ)/(2*π)-j)/(2*x)-k)+φ + (j:ℝ)*(2*π)
      field_simp
      ring
    rw [e,cos_add_int_mul_two_pi]

lemma closeToOne (e : ℝ) (he : |e| ≤ 1/2) : 7/8 ≤ cos e := by
  have b := one_sub_sq_div_two_le_cos (x:=e)
  nlinarith [sq_abs e,abs_nonneg e]

theorem phase (x U V : ℝ) (hx : 0 < x) (hu : x ≤ 1/2) :
    (∃ k : ℤ, |(k:ℝ)-U| ≤ π/(2*x)+1/2 ∧ cos (2*x*(V-k)) ≤ -(7/8)) ∧
    (∃ k : ℤ, |(k:ℝ)-U| ≤ π/(2*x)+1/2 ∧ 7/8 ≤ cos (2*x*(V-k))) := by
  constructor
  · obtain ⟨k,hk,e,he,hc⟩ := choose x U V π hx hu
    refine ⟨k,hk,?_⟩
    rw [hc,cos_add_pi]
    exact neg_le_neg (closeToOne e he)
  · obtain ⟨k,hk,e,he,hc⟩ := choose x U V 0 hx hu
    refine ⟨k,hk,?_⟩
    rw [hc,add_zero]
    exact closeToOne e he

theorem tail (N u : ℝ) (hn : 0 < N) :
    u/2 - u^2/(4*N) = -(u-2*N)/2 - (u-2*N)^2/(4*N) := by
  field_simp
  ring

#print axioms choose
#print axioms phase
#print axioms tail
end WordGaussian
