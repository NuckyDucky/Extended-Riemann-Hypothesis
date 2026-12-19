import SuperZeta.MemePrecision
import RotationGeometry

/-!
The two branches of the original inverse give an orthogonal pair of
directions. Squared projections read the same norm used by the split
prime ellipse, with no approximation to π in either identity.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.MemeFrame
open SuperZeta.Meme

def P (x : ℝ) : ℝ := 2 * plusRoot (numerator x) (denominator x) + 3

def axis (t u v : ℝ) : ℝ := (u+t*v)^2 / (1+t^2)

theorem axis_nonneg (t u v : ℝ) : 0 ≤ axis t u v := by unfold axis; positivity

theorem slope_pos (x : ℝ) : 0 < P x := by
  have h := coefficient_difference_pos x
  have hs : (2*numerator x)^2 < discriminant (numerator x) (denominator x) := by
    unfold discriminant
    nlinarith only [sq_pos_of_pos h]
  have hq := Real.sq_sqrt ((sq_nonneg _).trans hs.le)
  have hr := Real.sqrt_nonneg (discriminant (numerator x) (denominator x))
  have H : 0 < 2*numerator x + Real.sqrt (discriminant (numerator x) (denominator x)) := by
    nlinarith only [hs, hq, hr]
  rw [P, plusRoot]
  field_simp
  linarith

theorem reciprocal (x : ℝ) :
    (numerator x - denominator x) * (P x ^ 2 - 1) = 4 * numerator x * P x := by
  have hr := plusRoot_is_root (numerator x) (denominator x) (coefficient_difference_pos x).ne'
  have ht := translated_quadratic (numerator x) (denominator x)
    (plusRoot (numerator x) (denominator x))
  rw [hr] at ht
  unfold P
  linarith only [ht]

theorem partner_product (x : ℝ) :
    P x * (2 * partner (plusRoot (numerator x) (denominator x)) + 3) = -1 :=
  partner_exchange _ (slope_pos x).ne'

theorem perpendicular {p q : ℝ} (h : p*q = -1) : axis p 1 q = 0 := by
  simp [axis,h]

theorem complementary {p q : ℝ} (h : p*q = -1) (u v : ℝ) :
    axis p u v + axis q u v = u^2 + v^2 := by
  have hp : p ≠ 0 := by intro he; rw [he, zero_mul] at h; norm_num at h
  have hq : q = -1/p := (eq_div_iff hp).mpr (by rw [mul_comm,h])
  subst q
  unfold axis
  field_simp
  ring

theorem ellipse (x a b : ℝ) :
    axis (P x) a (Real.sqrt 23*b) +
      axis (2*partner (plusRoot (numerator x) (denominator x))+3) a (Real.sqrt 23*b)
    = a^2 + 23*b^2 := by
  rw [complementary (partner_product x), mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 23)]

theorem ellipse_at_piHat (a b : ℝ) :
    axis (2*piHat+3) a (Real.sqrt 23*b) + axis (2*partner piHat+3) a (Real.sqrt 23*b)
      = a^2 + 23*b^2 :=
  ellipse (Real.exp 1) a b

theorem ellipse_depth {p a b : ℝ} (hp : 4*p = a^2 + 23*b^2) (n : ℝ) :
    (64*n^2 - axis (2*piHat+3) a (Real.sqrt 23*b) -
      axis (2*partner piHat+3) a (Real.sqrt 23*b)) / 4 = 16*n^2-p := by
  rw [sub_sub, ellipse_at_piHat, ← hp]
  ring

theorem partner_ramified_scale (a b : ℝ) :
    (-23*b)^2+23*a^2 = 23*(a^2+23*b^2) := by ring

theorem orthogonal_integer (a b : ℝ) :
    a*(-23*b) + (Real.sqrt 23*b)*(Real.sqrt 23*a) = 0 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 23)
  linear_combination a*b*hs

theorem anchor :
    8.682007272724/10^20 < Real.pi-piHat ∧ Real.pi-piHat < 8.682007272726/10^20 :=
  piHat_gap_precise

end FieldTarget.CylinderThesis.MemeFrame
