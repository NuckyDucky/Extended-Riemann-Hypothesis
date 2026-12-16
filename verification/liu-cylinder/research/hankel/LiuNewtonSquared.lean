import SuperZeta.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Algebra for the squared-coordinate logarithmic derivative.
The variable L below is the value of D'/D at x, when defined. -/
noncomputable section
namespace FieldTarget.NewtonReview

def presence (x L : ℂ) : ℝ := -L.im / x.im
def distanceWeight (x L : ℂ) : ℝ := (x * L).im / x.im

theorem slope (u L : ℂ) (h : (u^2).im ≠ 0) :
    (2*u*L).re = 2*u.re * (distanceWeight (u^2) L + ‖u^2‖ * presence (u^2) L) := by
  rw [norm_pow, Complex.sq_norm]
  unfold presence distanceWeight
  field_simp
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.normSq_apply]
  ring

theorem single (x : ℂ) (r : ℝ) (h : x.im ≠ 0) :
    presence x ((x + r)⁻¹) = 1 / ‖x + r‖ ^ 2 ∧
    distanceWeight x ((x + r)⁻¹) = r / ‖x + r‖ ^ 2 := by
  have hn : x + (r : ℂ) ≠ 0 := by
    intro e
    apply h
    simpa using congrArg Complex.im e
  have hd := (Complex.normSq_pos.mpr hn).ne'
  simp only [presence, distanceWeight, Complex.sq_norm, Complex.mul_im,
    Complex.inv_re, Complex.inv_im, Complex.add_im, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, add_zero]
  constructor <;> field_simp; ring

/-- The logarithmic derivatives of real linear factors add. -/
theorem finite_readings {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (x : ℂ) (h : x.im ≠ 0) :
    presence x (∑ i ∈ s, (x + r i)⁻¹) = ∑ i ∈ s, 1 / ‖x + r i‖ ^ 2 ∧
    distanceWeight x (∑ i ∈ s, (x + r i)⁻¹) =
      ∑ i ∈ s, r i / ‖x + r i‖ ^ 2 := by
  constructor
  · rw [presence, Complex.im_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (single x (r i) h).1
  · rw [distanceWeight, Finset.mul_sum, Complex.im_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (single x (r i) h).2

theorem finite_slope {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (u : ℂ) (hu : 0 ≤ u.re) (h : (u^2).im ≠ 0) :
    0 ≤ (2*u*(∑ i ∈ s, (u^2 + r i)⁻¹)).re := by
  obtain ⟨hp,hd⟩ := finite_readings s r (u^2) h
  rw [slope u _ h, hp, hd]
  exact mul_nonneg (by positivity)
    (add_nonneg (Finset.sum_nonneg fun i hi => div_nonneg (hr i hi) (sq_nonneg _))
      (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => by positivity)))

open SuperZeta.Spectrum

/-- At centre zero with D(x)=E(-x), the two moment matrices use entries
b_(i+j+1) and b_(i+j), where b is the cosine determinant's trace series. -/
theorem unit_minors :
    traceCoeff 1 1 * traceCoeff 1 3 - (traceCoeff 1 2)^2 = -844/4725 ∧
    traceCoeff 1 2 * traceCoeff 1 4 - (traceCoeff 1 3)^2 = -12284/297675 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := first_four_unit_coupling_traces
  have h₄ := newton_convolution 1 4
  norm_num [Finset.sum_range_succ, determinantCoeff, Nat.factorial,
    h₀,h₁,h₂,h₃] at h₄
  have e : traceCoeff 1 4 = 58292/2835 := by linarith
  norm_num [h₁,h₂,h₃,e]

end FieldTarget.NewtonReview
#print axioms FieldTarget.NewtonReview.slope
#print axioms FieldTarget.NewtonReview.single
#print axioms FieldTarget.NewtonReview.finite_slope
#print axioms FieldTarget.NewtonReview.unit_minors

