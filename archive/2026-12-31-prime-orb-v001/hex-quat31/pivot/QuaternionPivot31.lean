import Mathlib

/-! Algebra for the left and right ordered Schur readings. -/
noncomputable section
namespace QuaternionPivot31
open scoped Quaternion
open Quaternion

def twist (x z : ℍ[ℝ]) := (x-z)*x*(x-z)⁻¹
def restore (y z : ℍ[ℝ]) := (z-star y)⁻¹*y*(z-star y)

lemma rotate_re (c x : ℍ[ℝ]) (h : c ≠ 0) : (c*x*c⁻¹).re = x.re := by
  have cyclic (a b : ℍ[ℝ]) : (a*b).re = (b*a).re := by
    rw [Quaternion.re_mul,Quaternion.re_mul]
    ring
  rw [cyclic, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

theorem untwist (x z : ℍ[ℝ]) (h : normSq x ≠ normSq z) :
    z - star (twist x z) ≠ 0 ∧ restore (twist x z) z = x := by
  let y := twist x z
  have hc : x-z ≠ 0 := sub_ne_zero.mpr (fun e => h (congrArg normSq e))
  have hy : y*(x-z) = (x-z)*x := by
    unfold y twist
    rw [mul_assoc,inv_mul_cancel₀ hc,mul_one]
  have hr : y.re = x.re := rotate_re _ _ hc
  have hs : normSq y = normSq x := by
    have H := congrArg normSq hy
    rw [map_mul,map_mul,mul_comm (normSq (x-z))] at H
    exact mul_right_cancel₀ (Quaternion.normSq_ne_zero.mpr hc) H
  have hd : z - star y ≠ 0 := by
    intro e
    apply h
    rw [sub_eq_zero.mp e,Quaternion.normSq_star,hs]
  have ha : y + star y = x + star x := by
    rw [Quaternion.self_add_star',Quaternion.self_add_star',hr]
  have hb : y * star y = star x * x := by
    rw [Quaternion.self_mul_star,Quaternion.star_mul_self,hs]
  have he : (z - star y)*x = y*(z-star y) := by
    rw [sub_mul,mul_sub,hb]
    rw [mul_sub,sub_mul] at hy
    have sum := congrArg (fun t : ℍ[ℝ] => t*x) ha
    simp only [add_mul] at sum
    linear_combination (norm := abel) hy - sum
  refine ⟨hd,?_⟩
  change (z - star y)⁻¹ * y * (z - star y) = x
  rw [mul_assoc,← he,inv_mul_cancel_left₀ hd]

/-- The extra measurement goes on the j axis. -/
def carrier (w : ℂ) : ℍ[ℝ] := ⟨1,0,w.re,w.im⟩
def plane (z : ℂ) : ℍ[ℝ] := ⟨z.re,z.im,0,0⟩
def right (z w : ℂ) := (carrier w)⁻¹ * plane z * carrier w
def unpack (z : ℂ) (r : ℍ[ℝ]) : ℂ :=
  ⟨r.imK / (z.im+r.imI), -r.imJ / (z.im+r.imI)⟩

theorem ordered (z w : ℂ) (hz : z.im ≠ 0) :
    z.im + (right z w).imI ≠ 0 ∧ unpack z (right z w) = w := by
  let b := carrier w
  let r := right z w
  have hb : b ≠ 0 := by
    intro h
    have H := congrArg (fun q : ℍ[ℝ] => q.re) h
    simp [b,carrier] at H
  have hr : r.re = z.re := by
    have H := rotate_re b⁻¹ (plane z) (inv_ne_zero hb)
    rw [inv_inv] at H
    exact H
  have he : b*r = plane z*b := by
    change b*(b⁻¹*plane z*b) = _
    rw [← mul_assoc, mul_inv_cancel_left₀ hb]
  have hi := congrArg (fun q : ℍ[ℝ] => q.imI) he
  have hj := congrArg (fun q : ℍ[ℝ] => q.imJ) he
  have hk := congrArg (fun q : ℍ[ℝ] => q.imK) he
  simp [b,carrier,plane,hr] at hi hj hk
  have hj' : -r.imJ = w.im * (z.im + r.imI) := by linarith
  have hk' : r.imK = w.re * (z.im + r.imI) := by linarith
  have hd : z.im + r.imI ≠ 0 := by
    intro h
    rw [h,mul_zero] at hj' hk'
    rw [neg_eq_zero.mp hj',hk'] at hi
    apply hz
    linarith
  refine ⟨hd,Complex.ext ?_ ?_⟩
  · exact (div_eq_iff hd).2 hk'
  · exact (div_eq_iff hd).2 hj'

theorem either_chart (z w : ℂ) (h : z ≠ 0) :
    unpack z (right z w) = w ∨
    unpack (Complex.I * z) (right (Complex.I * z) w) = w := by
  by_cases hz : z.im = 0
  · have hr : z.re ≠ 0 := fun e => h (Complex.ext e hz)
    exact Or.inr (ordered _ w (by simp [Complex.mul_im,hr])).2
  · exact Or.inl (ordered _ w hz).2

#print axioms untwist
#print axioms ordered
#print axioms either_chart
end QuaternionPivot31
