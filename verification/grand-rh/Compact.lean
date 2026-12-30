import Mathlib

/- The kernel uses k(t)=cos(t/4)^6 within its support.
   cos(t/4)=c, sin(t/4)=s. The analytic transform is in Compact.md. -/
noncomputable section
namespace DeltaCompact

theorem square (c s : ℝ) :
    2*c^6 - 3*c^5*s + (30*s^2*c^4 - 6*c^6)/16 =
    c^4 * (30*(s/4-c/5)^2 + 17/40*c^2) := by ring

theorem probes (c s : ℝ) :
    0 ≤ 2*c^6 - 3*c^5*s + (30*s^2*c^4 - 6*c^6)/16 ∧
    0 ≤ 2*c^6 + 3*c^5*s + (30*s^2*c^4 - 6*c^6)/16 := by
  constructor
  · rw [square]; positivity
  · have := square c (-s)
    rw [neg_sq] at this
    rw [show 2*c^6+3*c^5*s = 2*c^6-3*c^5*(-s) by ring,this]
    positivity

/-- u is the square of the real part of the spectral square root. -/
def poly (H x g u : ℝ) := u*(u + g^2-H^2-x^2)-x^2*g^2

theorem spectral (H x g A B : ℝ)
    (hr : A^2 - B^2 = H^2 + x^2 - g^2) (hi : A*B = x*g) :
    poly H x g (A^2) = 0 := by
  unfold poly
  linear_combination A^2 * hr + (A*B+x*g) * hi

theorem cutoff (x g A : ℝ) (hx : -1/2 ≤ x) (hy : x ≤ 1/2) (hg : 21 ≤ g)
    (root : poly 20 x g (A^2) = 0) : A < 8/5 := by
  have e : x^2 ≤ 1/4 := by nlinarith
  have f : 441 ≤ g^2 := by nlinarith
  have low : 1559/2500 ≤ poly 20 x g (64/25) := by
    unfold poly
    nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr f)]
  by_contra! h
  have a : 64/25 ≤ A^2 := by nlinarith
  have b : 0 ≤ A^2 + 64/25 + g^2 - 20^2 - x^2 := by nlinarith
  unfold poly at root low
  nlinarith [mul_nonneg (sub_nonneg.mpr a) b]

def height (d : ℝ) := max 20 (1/(2*d)+1)
def score (d x A : ℝ) := x + d*(A - height d)

theorem wide (d x g A : ℝ) (hd : 5/184 ≤ d)
    (hx : -1/2 ≤ x) (hy : x ≤ 1/2) (hg : 21 ≤ g)
    (root : poly (height d) x g (A^2) = 0) : score d x A < 0 := by
  have h : height d = 20 := by
    unfold height
    apply max_eq_left
    have : 1/(2*d) ≤ 19 := (div_le_iff₀ (by linarith : 0 < 2*d)).mpr (by linarith)
    linarith
  rw [h] at root
  have a := cutoff _ _ _ hx hy hg root
  unfold score
  rw [h]
  nlinarith [mul_pos (show 0 < d by linarith) (show 0 < 8/5-A by linarith)]

/-- For the tail we only need A bounded by 3/4. -/
theorem tail (d x A : ℝ) (hd : 0 < d) (hx : x ≤ 1/2) (hA : A ≤ 3/4) :
    score d x A ≤ -d/4 := by
  have k : 1/(2*d)+1 ≤ height d := le_max_right _ _
  have p : 1/(2*d) ≤ height d - 1 := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 2*d)] at p
  unfold score
  nlinarith

theorem injective (H x g k A : ℝ) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (gt : x^2 < A^2) (gRoot : poly H x g (A^2) = 0)
    (kRoot : poly H x k (A^2) = 0) : g = k := by
  have h : (A^2-x^2)*(g^2-k^2) = 0 := by
    unfold poly at gRoot kRoot
    linear_combination gRoot - kRoot
  have e := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (ne_of_gt gt))
  nlinarith

#print axioms probes
#print axioms spectral
#print axioms cutoff
#print axioms wide
#print axioms tail
#print axioms injective
end DeltaCompact
