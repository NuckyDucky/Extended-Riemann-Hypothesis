import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PrimeOrb.DigitPolynomial29
open Polynomial

-- The linear and cubic terms have opposite signs at either end of the grid.
private theorem mixed_height {B H e c b A z : ℤ} (hB : B = 2*H) (hp : 0 < H)
    (he : 0 ≤ e) (he' : e < B) (hc : -B < c) (hc' : c ≤ 0)
    (hb : |b| ≤ H) (ha : 0 ≤ A) (ha' : A ≤ H) (hz : |z| ≤ 6) :
    |e + z*(c + z*(b + z*A))| < 127*B := by
  have hz2 : z*z ≤ 36 := by
    have h := mul_le_mul hz hz (abs_nonneg z) (by decide : (0:ℤ) ≤ 6)
    rwa [← abs_mul, abs_of_nonneg (mul_self_nonneg z)] at h
  have hodd : |c + z*z*A| ≤ 36*H := by
    have h := mul_le_mul hz2 ha' ha (by decide : (0:ℤ) ≤ 36)
    have h0 := mul_nonneg (mul_self_nonneg z) ha
    rw [abs_le]
    omega
  have h1 := mul_le_mul hz hodd (abs_nonneg _) (by decide : (0:ℤ) ≤ 6)
  have h2 := mul_le_mul hz2 hb (abs_nonneg _) (by decide : (0:ℤ) ≤ 36)
  rw [← abs_mul] at h1
  rw [← abs_of_nonneg (mul_self_nonneg z), ← abs_mul] at h2
  rw [show e + z*(c + z*(b + z*A)) = e + z*z*b + z*(c + z*z*A) by ring]
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) h1)) ?_
  rw [abs_of_nonneg he]
  omega

private theorem mixed_nonneg {B H x : ℤ} (hB : B = 2*H) (hp : 0 < H)
    (hx : 0 ≤ x) (h : x ≤ H*B^3) :
    ∃ P : ℤ[X], P.eval B = x ∧ P.natDegree ≤ 3 ∧
      ∀ z : ℤ, |z| ≤ 6 → |P.eval z| < 127*B := by
  have pos : 0 < B := by omega
  let v := x / B
  let e := x % B
  have he : 0 ≤ e := Int.emod_nonneg x pos.ne'
  have he' : e < B := Int.emod_lt_of_pos x pos
  have ev : e + B*v = x := Int.emod_add_mul_ediv x B
  have hv : 0 ≤ v := (Int.ediv_nonneg_iff_of_pos pos).mpr hx
  have hv' : v ≤ H*B^2 := by
    refine le_of_mul_le_mul_left ?_ pos
    rw [show B*(H*B^2) = H*B^3 by ring]
    omega
  -- Round v/B up, then w/B to the nearest integer.
  let w := -((-v) / B)
  let c := -((-v) % B)
  have hc : -B < c := neg_lt_neg (Int.emod_lt_of_pos (-v) pos)
  have hc' : c ≤ 0 := neg_nonpos.mpr (Int.emod_nonneg (-v) pos.ne')
  have cw : c + B*w = v := by
    unfold c w
    rw [mul_neg]
    have := Int.emod_add_mul_ediv (-v) B
    omega
  have hw : 0 ≤ w := by
    refine le_of_mul_le_mul_left ?_ pos
    rw [mul_zero]
    omega
  have hw' : w ≤ H*B := by
    by_contra! bad
    have step := mul_le_mul_of_nonneg_left (show H*B+1 ≤ w by omega) pos.le
    rw [show B*(H*B+1) = H*B^2+B by ring] at step
    omega
  let A := (w+H) / B
  let b := (w+H) % B - H
  have hb : |b| ≤ H := by
    have := Int.emod_nonneg (w+H) pos.ne'
    have lt := Int.emod_lt_of_pos (w+H) pos
    unfold b
    rw [abs_le]
    omega
  have ba : b + B*A = w := by
    unfold b A
    have := Int.emod_add_mul_ediv (w+H) B
    omega
  have ha : 0 ≤ A := (Int.ediv_nonneg_iff_of_pos pos).mpr (by omega)
  have ha' : A ≤ H := by
    have lt : A < H+1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by rw [add_mul, one_mul]; omega)
    omega
  refine ⟨C e + X*(C c + X*(C b + X*C A)), ?_, ?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_X, eval_C, ba, cw, ev]
  · apply natDegree_add_le_of_degree_le
    · simp
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    refine Nat.add_le_add_left (m := 2) ?_ 1
    apply natDegree_add_le_of_degree_le
    · simp
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    refine Nat.add_le_add_left (m := 1) ?_ 1
    apply natDegree_add_le_of_degree_le
    · simp
    exact natDegree_mul_le.trans (by simp)
  · intro z hz
    simp only [eval_add, eval_mul, eval_X, eval_C]
    exact mixed_height hB hp he he' hc hc' hb ha ha' hz

/-- Any even radix, including the inclusive half-capacity endpoint. -/
theorem four_radix {B H x : ℤ} (hB : B = 2*H) (hp : 0 < H) (hx : |x| ≤ B^4/2) :
    ∃ P : ℤ[X], P.eval B = x ∧ P.natDegree ≤ 3 ∧
      ∀ z : ℤ, |z| ≤ 6 → |P.eval z| < 127*B := by
  have eq : B^4 = 2*(H*B^3) := by rw [hB]; ring
  rw [eq] at hx
  obtain ⟨P,he,hd,hz⟩ := mixed_nonneg hB hp (abs_nonneg x) (by omega)
  rcases le_total 0 x with h | h
  · exact ⟨P,he.trans (abs_of_nonneg h),hd,hz⟩
  refine ⟨-P, ?_, ?_, ?_⟩
  · rw [eval_neg, he, abs_of_nonpos h, neg_neg]
  · rw [natDegree_neg]
    exact hd
  · intro z hzm
    rw [eval_neg, abs_neg]
    exact hz z hzm

theorem scalar_four (s : ℕ) (x : ℤ) (hx : |x| ≤ (2:ℤ)^s) :
    ∃ P : ℤ[X], P.eval ((2:ℤ)^(s/4+1)) = x ∧ P.natDegree ≤ 3 ∧
      ∀ z : ℤ, |z| ≤ 6 → |P.eval z| < (2:ℤ)^(s/4+8) := by
  have h : (2:ℤ)^(s+1) ≤ ((2:ℤ)^(s/4+1))^4 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_succ] at h
  have hp : 0 < (2:ℤ)^(s/4) := by positivity
  have hb : (2:ℤ)^(s/4+1) = 2*(2:ℤ)^(s/4) := pow_succ' _ _
  obtain ⟨P,he,hd,hz⟩ := four_radix (x := x) hb hp (by omega)
  refine ⟨P,he,hd,fun z hzm => (hz z hzm).trans_le ?_⟩
  rw [hb, pow_add, show (2:ℤ)^8 = 256 by norm_num]
  omega

#print axioms four_radix
#print axioms scalar_four
end PrimeOrb.DigitPolynomial29
