import Mathlib

noncomputable section
namespace GreenQuaternionMark

abbrev H := Quaternion ℝ
def lift (q : H) : DualNumber H := ⟨q,1⟩
def mark (q : H) : DualNumber H := (lift q)^2
def unmark (z : DualNumber H) : H := (1/2 : ℝ) • z.snd

theorem body (q : H) : (mark q).fst = q*q := by
  rw [mark, pow_two, TrivSqZeroExt.fst_mul]
  rfl

theorem tangent (q : H) : (mark q).snd = q+q := by
  rw [mark, pow_two, DualNumber.snd_mul]
  change q * 1 + 1 * q = q + q
  rw [mul_one, one_mul]

theorem recover (q : Quaternion ℝ) : unmark (mark q) = q := by
  rw [unmark, tangent, smul_add, ← add_smul, show (1/2:ℝ)+1/2 = 1 by norm_num, one_smul]

theorem same_body (q : H) : (mark (-q)).fst = (mark q).fst := by
  rw [body, body, neg_mul_neg]

theorem pure (q : H) (h : q.re = 0) :
    -(mark q).fst.re = q.imI^2 + q.imJ^2 + q.imK^2 := by
  rw [body, Quaternion.re_mul, h]
  ring

theorem bound (q : H) (h : q.re = 0) : |q.imK| ≤ Real.sqrt (-(mark q).fst.re) := by
  rw [pure q h]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem sharp (q : H) (h : q.re = 0) :
    Real.sqrt (-(mark q).fst.re) = |q.imK| ↔ q.imI = 0 ∧ q.imJ = 0 := by
  rw [pure q h]
  constructor
  · intro e
    have he := congrArg (fun x : ℝ => x^2) e
    change Real.sqrt (q.imI^2 + q.imJ^2 + q.imK^2) ^ 2 = |q.imK|^2 at he
    rw [Real.sq_sqrt (by positivity), sq_abs] at he
    constructor <;> nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ]
  · rintro ⟨hi,hj⟩
    rw [hi, hj]
    simp [Real.sqrt_sq_eq_abs]

#print axioms body
#print axioms tangent
#print axioms recover
#print axioms same_body
#print axioms pure
#print axioms bound
#print axioms sharp
end GreenQuaternionMark
