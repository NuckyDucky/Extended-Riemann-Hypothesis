import TentAverage

/-!
Approximation of the powers used by the smooth weight, using
one, two or three of the signed coordinates. The three estimates
are local and apply to every 0 ≤ v ≤ 1.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Cell.Projection

def fromTwo3 (v : ℝ) := (3*v^2-1)/2
def fromTwo4 (v : ℝ) := 2*v^2-1
def fromThree4 (v : ℝ) := (1 - 6*v^2 + 8*v^3)/3

theorem remainder (v : ℝ) :
    v^3 - fromTwo3 v = (1-v)^2 * (v+1/2) ∧
    v^4 - fromTwo4 v = (1-v)^2 * (1+v)^2 ∧
    v^4 - fromThree4 v = -(1-v)^3 * (v+1/3) := by
  unfold fromTwo3 fromTwo4 fromThree4
  constructor
  · ring
  constructor <;> ring

theorem one {v h : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1) (he : 1-v ≤ h) :
    |v^2-1| ≤ 4*h ∧ |v^3-1| ≤ 4*h ∧ |v^4-1| ≤ 4*h := by
  have h2 : v^2 ≤ 1 := pow_le_one₀ hv hu
  have h3 : v^3 ≤ 1 := pow_le_one₀ hv hu
  have h4 : v^4 ≤ 1 := pow_le_one₀ hv hu
  have h0 : 0 ≤ 1-v := sub_nonneg.mpr hu
  have g2 := mul_le_mul_of_nonneg_left (show 1+v ≤ 4 by linarith) h0
  have g3 := mul_le_mul_of_nonneg_left (show 1+v+v^2 ≤ 4 by linarith) h0
  have g4 := mul_le_mul_of_nonneg_left (show 1+v+v^2+v^3 ≤ 4 by linarith) h0
  rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr h3),
      abs_of_nonpos (sub_nonpos.mpr h4)]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem two {v h : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1) (he : 1-v ≤ h) :
    |v^3-fromTwo3 v| ≤ 4*h^2 ∧ |v^4-fromTwo4 v| ≤ 4*h^2 := by
  have h0 : 0 ≤ 1-v := sub_nonneg.mpr hu
  have hh := pow_le_pow_left₀ h0 he 2
  have hq : (1+v)^2 ≤ 4 := by
    have := pow_le_pow_left₀ (show 0 ≤ 1+v by linarith) (show 1+v ≤ 2 by linarith) 2
    linarith
  rw [(remainder v).1, (remainder v).2.1, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), mul_comm (4:ℝ)]
  exact ⟨mul_le_mul hh (by linarith) (by positivity) (by positivity),
    mul_le_mul hh hq (by positivity) (by positivity)⟩

theorem three {v h : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1) (he : 1-v ≤ h) :
    |v^4-fromThree4 v| ≤ 4*h^3 := by
  have h0 : 0 ≤ 1-v := sub_nonneg.mpr hu
  have hh := pow_le_pow_left₀ h0 he 3
  have hh0 : 0 ≤ h := h0.trans he
  rw [(remainder v).2.2, neg_mul, abs_neg, abs_of_nonneg (by positivity), mul_comm (4:ℝ)]
  exact mul_le_mul hh (by linarith) (by positivity) (by positivity)

def combine (d a b c : ℝ) := 6*d^2*a - 8*d^3*b + 3*d^4*c

theorem weighted {d a b c u v w B : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : |a-u| ≤ B) (hb : |b-v| ≤ B) (hc : |c-w| ≤ B) :
    |combine d a b c - combine d u v w| ≤ 17*d^2*B := by
  have hn := (abs_nonneg _).trans ha
  have h3 : d^3 ≤ d^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hd'
  have h4 : d^4 ≤ d^2 := by
    rw [show (4 : ℕ) = 3+1 by rfl, pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hd').trans h3
  rw [show combine d a b c - combine d u v w =
      6*d^2*(a-u) - 8*d^3*(b-v) + 3*d^4*(c-w) by unfold combine; ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub _ _) (le_refl _)).trans ?_
  rw [abs_mul (6*d^2) (a-u), abs_mul (8*d^3) (b-v), abs_mul (3*d^4) (c-w),
    abs_of_nonneg (show 0 ≤ 6*d^2 by positivity),
    abs_of_nonneg (show 0 ≤ 8*d^3 by positivity), abs_of_nonneg (show 0 ≤ 3*d^4 by positivity)]
  linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 6*d^2 by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 8*d^3 by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 3*d^4 by positivity),
    mul_le_mul_of_nonneg_right h3 hn, mul_le_mul_of_nonneg_right h4 hn]

theorem powers {d v h : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hv : 0 ≤ v) (hu : v ≤ 1) (he : 1-v ≤ h) :
    |combine d (v^2) (v^3) (v^4) - combine d 1 1 1| ≤ 68*d^2*h ∧
    |combine d (v^2) (v^3) (v^4) -
      combine d (v^2) (fromTwo3 v) (fromTwo4 v)| ≤ 68*d^2*h^2 ∧
    |combine d (v^2) (v^3) (v^4) -
      combine d (v^2) (v^3) (fromThree4 v)| ≤ 68*d^2*h^3 := by
  have hh : 0 ≤ h := (sub_nonneg.mpr hu).trans he
  obtain ⟨h2,h3,h4⟩ := one hv hu he
  obtain ⟨g3,g4⟩ := two hv hu he
  have g2 : |v^2-v^2| ≤ 4*h^2 := by rw [sub_self, abs_zero]; positivity
  have f2 : |v^2-v^2| ≤ 4*h^3 := by rw [sub_self, abs_zero]; positivity
  have f3 : |v^3-v^3| ≤ 4*h^3 := by rw [sub_self, abs_zero]; positivity
  refine ⟨(weighted hd hd' h2 h3 h4).trans_eq ?_,
    (weighted hd hd' g2 g3 g4).trans_eq ?_,
    (weighted hd hd' f2 f3 (three hv hu he)).trans_eq ?_⟩ <;> ring

#print axioms powers
#print axioms remainder
#print axioms one
#print axioms two
#print axioms three
#print axioms weighted
end FieldTarget.CylinderThesis.TurnPulse.Cell.Projection
