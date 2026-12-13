import CylinderOrderedPaint

/-! A third quaternion axis for a signed three-class score. The same
unit cannot have square -1 and cube 1. Two order-three rotors can
give it as a quotient. Radii are separate from the unit directions. -/
namespace FieldTarget.PrimePairs.TwistPaint.Tertiary
open PrimeHorn
open scoped Quaternion
noncomputable section

theorem no_literal_sign (a b c : ℍ[ℝ]) (h : a*b*c = 1) : -(a*b*c) ≠ I := by
  rw [h]
  intro h'
  have t := congrArg (fun q : ℍ[ℝ] => q.re) h'
  norm_num [I] at t

theorem no_same_root (q : ℍ[ℝ]) (h : q^2 = -1) : q^3 ≠ 1 := by
  intro h'
  rw [show (3:ℕ) = 2+1 by decide, pow_succ, h, neg_one_mul] at h'
  have hq : q = -1 := neg_eq_iff_eq_neg.mp h'
  rw [hq, sq, neg_mul_neg, one_mul] at h
  have t := congrArg (fun x : ℍ[ℝ] => x.re) h
  norm_num at t

theorem pair_recovers (a b c : ℍ[ℝ]) (hs : a^2 = -1) (h : a*b*c = 1) :
    -(b*c) = a := by
  calc
    _ = a * (a*b*c) := by rw [← mul_assoc, ← mul_assoc, ← sq, hs, neg_one_mul, neg_mul]
    _ = a := by rw [h,mul_one]

def E := I
def F := J
def G := -K
def R := turn^2

theorem units : E^2 = -1 ∧ F^2 = -1 ∧ G^2 = -1 ∧
    E*F*G = 1 ∧ G*F*E = -1 ∧ -(F*G) = E := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Quaternion.ext <;>
    norm_num [sq, E,F,G,I,J,K]

theorem rotor : R = ⟨-1/2,1/2,1/2,-(1/2)⟩ := by
  rw [R,recorded_turn,sq]
  apply Quaternion.ext <;> norm_num

theorem cycle : paint R E = F ∧ paint R F = G ∧ paint R G = E := by
  rw [rotor]
  refine ⟨?_,?_,?_⟩ <;> apply Quaternion.ext <;>
    norm_num [paint,E,F,G,I,J,K]

theorem quotient_of_cube_roots :
    R^3 = 1 ∧ (E*R)^3 = 1 ∧ R ≠ 1 ∧ E*R ≠ 1 ∧
      (E*R)*star R = E ∧ R*star R = 1 ∧ star R*R = 1 := by
  rw [rotor]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply Quaternion.ext <;> norm_num [pow_succ]
  · apply Quaternion.ext <;> norm_num [pow_succ,E,I]
  · intro he
    have ht := congrArg (fun q : ℍ[ℝ] => q.re) he
    norm_num at ht
  · intro he
    have ht := congrArg (fun q : ℍ[ℝ] => q.re) he
    norm_num [E,I] at ht
  · apply Quaternion.ext <;> norm_num [E,I]
  · apply Quaternion.ext <;> norm_num
  · apply Quaternion.ext <;> norm_num

def paint3 (a b c : ℝ) : ℍ[ℝ] := ⟨0,a,b,-c⟩

theorem cycle_paint (a b c : ℝ) : paint R (paint3 a b c) = paint3 c a b := by
  rw [rotor]
  apply Quaternion.ext <;> norm_num [paint3,paint] <;> ring

theorem imbalance (a b c : ℝ) :
    2 * sqSize (paint3 a b c - paint R (paint3 a b c)) =
      (a+b-2*c)^2 + 3*(a-b)^2 := by
  rw [cycle_paint]
  simp [sqSize,paint3]
  ring

def u (t a b c : ℝ) := Real.exp (t*(2*a-b-c))
def v (t a b c : ℝ) := Real.exp (t*(2*b-c-a))
def w (t a b c : ℝ) := Real.exp (t*(2*c-a-b))
def leftQ (x : ℝ) : ℍ[ℝ] := ⟨0,x,0,0⟩
def midQ (y : ℝ) : ℍ[ℝ] := ⟨0,0,y,0⟩
def rightQ (z : ℝ) : ℍ[ℝ] := ⟨0,0,0,-z⟩

theorem unit_volume (t a b c : ℝ) : u t a b c * v t a b c * w t a b c = 1 := by
  unfold u v w
  rw [← Real.exp_add,← Real.exp_add,show t*(2*a-b-c)+t*(2*b-c-a)+t*(2*c-a-b) = 0 by ring,
    Real.exp_zero]

theorem lifted_product (t a b c : ℝ) :
    leftQ (u t a b c) * midQ (v t a b c) * rightQ (w t a b c) = 1 := by
  apply Quaternion.ext <;> simp [leftQ,midQ,rightQ]
  exact unit_volume t a b c

theorem two_radii (t a b c : ℝ) :
    u t a b c * v t a b c = Real.exp (t*(a+b-2*c)) ∧
    u t a b c / v t a b c = Real.exp (3*t*(a-b)) := by
  unfold u v
  rw [← Real.exp_add,← Real.exp_sub]
  constructor <;> congr 1 <;> ring

theorem reciprocal_third (t a b c : ℝ) :
    -(leftQ (u t a b c)*midQ (v t a b c)) =
      rightQ (Real.exp (t*(a+b-2*c))) := by
  rw [← (two_radii t a b c).1]
  apply Quaternion.ext <;> simp [leftQ,midQ,rightQ]

theorem short_iff (t a b c : ℝ) (ht : 0 < t) :
    w t a b c < 1 ↔ 0 < a+b-2*c := by
  rw [w, Real.exp_lt_one_iff]
  constructor
  · intro h
    by_contra! hh
    exact h.not_ge (mul_nonneg ht.le (by linarith))
  · intro h
    exact mul_neg_of_pos_of_neg ht (by linarith)

theorem recovered_score (t a b c : ℝ) : -Real.log (w t a b c) = t*(a+b-2*c) := by
  rw [w,Real.log_exp]
  ring

theorem mirror_invariant (t a b c : ℝ) :
    u t b a c = v t a b c ∧ v t b a c = u t a b c ∧ w t b a c = w t a b c := by
  unfold u v w
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> ring

theorem no_overcharge (t a b c : ℝ) :
    (u t a b c ^ 2 + v t a b c ^ 2)/2 - (u t a b c - v t a b c)^2 / 2 =
      Real.exp (t*(a+b-2*c)) := by
  rw [← (two_radii t a b c).1]
  ring

theorem unconstrained (t : ℝ) (ht : 0 < t) (s : ℝ) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a = b ∧
      u t a b c * v t a b c * w t a b c = 1 ∧ u t a b c * v t a b c = Real.exp s := by
  let a := max (s/(2*t)) 0
  let c := max (-(s/(2*t))) 0
  refine ⟨a,a,c,le_max_right _ _,le_max_right _ _,le_max_right _ _,rfl,unit_volume _ _ _ _,?_⟩
  rw [(two_radii _ _ _ _).1]
  congr 1
  have hd : a - c = s/(2*t) := by
    unfold a c
    rcases le_total (s/(2*t)) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  rw [show a+a-2*c = 2*(a-c) by ring, hd]
  field_simp

end
end FieldTarget.PrimePairs.TwistPaint.Tertiary

#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.no_literal_sign
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.no_same_root
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.pair_recovers
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.units
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.rotor
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.cycle
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.quotient_of_cube_roots
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.cycle_paint
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.imbalance
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.unit_volume
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.lifted_product
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.two_radii
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.reciprocal_third
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.short_iff
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.recovered_score
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.mirror_invariant
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.no_overcharge
#print axioms FieldTarget.PrimePairs.TwistPaint.Tertiary.unconstrained
