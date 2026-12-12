import SignedPrimePairFourth

/-! The signed lift of a mirror and the recorded turn. The mirror acts
on quaternions by conjugating the quaternion conjugate. The sign of the
lift is an extra observation and cannot be inferred from rotated axes. -/
namespace FieldTarget.PrimePairs.TwistPaint
open PrimeHorn
open scoped Quaternion
noncomputable section

def ell : ℍ[ℝ] := ⟨0,Real.sqrt 2/2,-(Real.sqrt 2/2),0⟩
def turn : ℍ[ℝ] :=
  let h := CylinderTripletFrames.turnRotor
  ⟨h.re,h.imI,h.imJ,h.imK⟩

theorem recorded_turn : turn = ⟨1/2,1/2,1/2,-(1/2)⟩ := by
  unfold turn
  rw [CylinderTripletFrames.turnRotor_eq]
  norm_num

theorem ell_square : ell^2 = -1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [sq]
  apply Quaternion.ext <;> simp [ell]
  nlinarith only [h]

theorem turn_cube : turn^3 = ell^2 := by
  rw [recorded_turn,ell_square,show (3:ℕ) = 2+1 by decide,pow_succ,sq]
  apply Quaternion.ext <;> norm_num

theorem ell_units : ell * star ell = 1 ∧ star ell * ell = 1 := by
  have h : star ell = -ell := by apply Quaternion.ext <;> simp [ell]
  rw [h,mul_neg,neg_mul,← sq,ell_square,neg_neg]
  exact ⟨rfl,rfl⟩

theorem ell_reverses_turn : ell * turn * star ell = star turn := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [recorded_turn]
  apply Quaternion.ext <;> simp [ell] <;> nlinarith only [h]

theorem mirror_as_lift (q : ℍ[ℝ]) : mirror q = ell * star q * star ell := by
  have he (a : ℝ) : Real.sqrt 2 ^ 2 * a = 2*a := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  apply Quaternion.ext <;> simp [mirror,ell] <;>
    nlinarith only [he q.re,he q.imI,he q.imJ,he q.imK]

theorem mirror_gap_square (p q : ℍ[ℝ]) :
    mirror (gap p q) = ell^2 * gap (mirror p) (mirror q) := by
  rw [mirror_gap_axial,ell_square,neg_one_mul]

theorem lift_preserves_projection (u v : ℍ[ℝ]) :
    paint (-u) v = paint u v := by simp [paint]

theorem center_coordinates (q : ℍ[ℝ]) (hi : q * I = I * q) (hj : q * J = J * q) :
    q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0 := by
  have hu := congrArg (fun r : ℍ[ℝ] => r.imJ) hi
  have hv := congrArg (fun r : ℍ[ℝ] => r.imK) hi
  have hw := congrArg (fun r : ℍ[ℝ] => r.imK) hj
  simp [I,J] at hu hv hw
  exact ⟨by linarith,by linarith,by linarith⟩

theorem no_central_root (q : ℍ[ℝ]) (hi : q * I = I * q) (hj : q * J = J * q) :
    q^2 ≠ -1 := by
  intro h
  obtain ⟨hx,hy,hz⟩ := center_coordinates q hi hj
  have hh := congrArg (fun r : ℍ[ℝ] => r.re) h
  simp [sq,hx,hy,hz] at hh
  nlinarith [sq_nonneg q.re]

def unitLift (q : ℍ[ℝ]) := q * star q = 1 ∧ star q * q = 1

theorem pose_ambiguity {u v : ℍ[ℝ]} (hu : unitLift u) (hv : unitLift v)
    (hi : paint u I = paint v I) (hj : paint u J = paint v J) :
    v = u ∨ v = -u := by
  let q := star u * v
  have comm (a : ℍ[ℝ]) (h : paint u a = paint v a) : q*a = a*q := by
    calc
      _ = star u * (paint v a) * v := by simp [paint,q,mul_assoc,hv.2]
      _ = star u * (paint u a) * v := by rw [h]
      _ = a*q := by
        unfold paint q
        rw [← mul_assoc (star u) (u*a),← mul_assoc (star u) u,hu.2,one_mul,mul_assoc]
  obtain ⟨hx,hy,hz⟩ := center_coordinates q (comm I hi) (comm J hj)
  have hq : q * star q = 1 := by
    simp [q, star_mul, mul_assoc, ← mul_assoc v (star v) u, hv.1, hu.2]
  have hr := congrArg (fun r : ℍ[ℝ] => r.re) hq
  simp [hx,hy,hz] at hr
  have hs : q.re = 1 ∨ q.re = -1 := by
    have e : (q.re - 1)*(q.re + 1) = 0 := by nlinarith only [hr]
    rcases mul_eq_zero.mp e with h|h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  have hrec : u*q = v := by dsimp [q]; rw [← mul_assoc,hu.1,one_mul]
  rcases hs with h|h
  · have he : q = 1 := by apply Quaternion.ext <;> simp [h,hx,hy,hz]
    exact Or.inl (by rw [← hrec,he,mul_one])
  · have he : q = -1 := by apply Quaternion.ext <;> simp [h,hx,hy,hz]
    exact Or.inr (by rw [← hrec,he,mul_neg_one])

def markSign (q : ℍ[ℝ]) := q.re + 2*q.imI + 4*q.imJ + 8*q.imK

theorem one_bit_recovers {u v : ℍ[ℝ]} (hu : unitLift u) (hv : unitLift v)
    (hi : paint u I = paint v I) (hj : paint u J = paint v J)
    (hn : markSign u ≠ 0) (hs : 0 < markSign u ↔ 0 < markSign v) : v = u := by
  rcases pose_ambiguity hu hv hi hj with h|h
  · exact h
  · have he : markSign v = -markSign u := by rw [h]; simp [markSign]; ring
    rw [he] at hs
    rcases lt_or_gt_of_ne hn with hneg|hpos
    · linarith [hs.mpr (by linarith)]
    · linarith [hs.mp hpos]

def word (neg reflected : Bool) (r : Fin 3) : ℍ[ℝ] :=
  let q := (if reflected then ell else 1) * turn^r.val
  if neg then -q else q

theorem word_sign_ne (neg reflected : Bool) (r : Fin 3) :
    markSign (word neg reflected r) ≠ 0 := by
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  fin_cases r <;> cases neg <;> cases reflected <;>
    norm_num [word,markSign,recorded_turn,ell,sq] <;> linarith

theorem unit_mul {p q : ℍ[ℝ]} (hp : unitLift p) (hq : unitLift q) : unitLift (p*q) := by
  constructor
  · rw [star_mul, mul_assoc, ← mul_assoc q, hq.1, one_mul, hp.1]
  · rw [star_mul, mul_assoc, ← mul_assoc (star p), hp.2, one_mul, hq.2]

theorem word_unit (n r : Bool) (k : Fin 3) : unitLift (word n r k) := by
  have hi : unitLift 1 := by simp [unitLift]
  have ht : unitLift turn := by
    rw [recorded_turn]
    constructor <;> apply Quaternion.ext <;> norm_num
  have he : unitLift (if r then ell else 1) := by
    split
    · exact ell_units
    · exact hi
  have hp (j : ℕ) : unitLift (turn^j) := by
    induction j with
    | zero => simpa only [pow_zero] using hi
    | succ j ih => rw [pow_succ]; exact unit_mul ih ht
  have hw := unit_mul he (hp k.val)
  unfold word
  cases n
  · exact hw
  · have hneg (x : ℍ[ℝ]) (hx : unitLift x) : unitLift (-x) := by
      rw [unitLift,star_neg,neg_mul_neg,neg_mul_neg]
      exact hx
    exact hneg _ hw

theorem word_recovery (n r : Bool) (k : Fin 3) (v : ℍ[ℝ]) (hv : unitLift v)
    (hi : paint (word n r k) I = paint v I) (hj : paint (word n r k) J = paint v J)
    (hs : 0 < markSign (word n r k) ↔ 0 < markSign v) : v = word n r k :=
  one_bit_recovers (word_unit n r k) hv hi hj (word_sign_ne n r k) hs

theorem third_turn_sign (q : ℍ[ℝ]) :
    paint (turn^3) q = paint 1 q ∧ markSign (turn^3) = -1 ∧ markSign 1 = 1 := by
  rw [turn_cube,ell_square,lift_preserves_projection]
  norm_num [markSign]

end
end FieldTarget.PrimePairs.TwistPaint

#print axioms FieldTarget.PrimePairs.TwistPaint.recorded_turn
#print axioms FieldTarget.PrimePairs.TwistPaint.ell_square
#print axioms FieldTarget.PrimePairs.TwistPaint.turn_cube
#print axioms FieldTarget.PrimePairs.TwistPaint.ell_units
#print axioms FieldTarget.PrimePairs.TwistPaint.ell_reverses_turn
#print axioms FieldTarget.PrimePairs.TwistPaint.mirror_as_lift
#print axioms FieldTarget.PrimePairs.TwistPaint.mirror_gap_square
#print axioms FieldTarget.PrimePairs.TwistPaint.lift_preserves_projection
#print axioms FieldTarget.PrimePairs.TwistPaint.center_coordinates
#print axioms FieldTarget.PrimePairs.TwistPaint.no_central_root
#print axioms FieldTarget.PrimePairs.TwistPaint.pose_ambiguity
#print axioms FieldTarget.PrimePairs.TwistPaint.one_bit_recovers
#print axioms FieldTarget.PrimePairs.TwistPaint.word_sign_ne
#print axioms FieldTarget.PrimePairs.TwistPaint.unit_mul
#print axioms FieldTarget.PrimePairs.TwistPaint.word_unit
#print axioms FieldTarget.PrimePairs.TwistPaint.word_recovery
#print axioms FieldTarget.PrimePairs.TwistPaint.third_turn_sign
