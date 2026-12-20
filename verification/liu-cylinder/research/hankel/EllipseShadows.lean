import MemeTriad

/-!
A centered ellipse in the original three paint directions. The green and blue
support readings and the area leave exactly the two discriminant -23 forms.
The red reading separates them.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open Triad (s ss s_pos paint)
open Set

structure Form where
  a : ℝ
  b : ℝ
  c : ℝ
  deriving DecidableEq

def val (F : Form) (x y : ℝ) := F.a*x^2 + F.b*x*y + F.c*y^2
def disc (F : Form) := 4*F.a*F.c-F.b^2
def dual (F : Form) (p q : ℝ) := 4*F.c*p^2-4*F.b*p*q+4*F.a*q^2
def supportSq (F : Form) (p q : ℝ) := dual F p q / disc F
def red (F : Form) := supportSq F 1 0
def green (F : Form) := supportSq F (1/2) (s/2)
def blue (F : Form) := supportSq F (1/2) (-s/2)
def principal : Form := ⟨1,1,6⟩
def other : Form := ⟨2,1,3⟩

theorem certificate (F : Form) (p q x y : ℝ) :
    dual F p q * val F x y - disc F * (p*x+q*y)^2 =
      ((F.b*p-2*F.a*q)*x+(2*F.c*p-F.b*q)*y)^2 := by
  unfold dual val disc
  ring

theorem dual_pos (F : Form) (ha : 0 < F.a) (hd : 0 < disc F)
    (p q : ℝ) (hp : p ≠ 0) : 0 < dual F p q := by
  have h : F.a * dual F p q = (2*F.a*q-F.b*p)^2+disc F*p^2 := by
    unfold dual disc
    ring
  have ht : 0 < F.a * dual F p q := by
    rw [h]
    positivity
  exact pos_of_mul_pos_right ht ha.le

/-- The reading is the attained maximum of the squared projection on Q ≤ 1. -/
theorem attained (F : Form) (ha : 0 < F.a) (hd : 0 < disc F)
    (p q : ℝ) (hp : p ≠ 0) :
    IsGreatest {v : ℝ | ∃ x y, val F x y ≤ 1 ∧ v = (p*x+q*y)^2}
      (supportSq F p q) := by
  have hr := dual_pos F ha hd p q hp
  let X := 4*F.c*p-2*F.b*q
  let Y := 4*F.a*q-2*F.b*p
  let t := Real.sqrt (disc F * dual F p q)
  have ht : 0 < t := Real.sqrt_pos.mpr (mul_pos hd hr)
  have hh : t^2 = disc F * dual F p q := Real.sq_sqrt (mul_pos hd hr).le
  constructor
  · refine ⟨X/t,Y/t,?_,?_⟩
    · have hv : val F (X/t) (Y/t) = (disc F*dual F p q)/t^2 := by
        unfold val disc dual X Y
        ring
      rw [hv,← hh,div_self (pow_ne_zero 2 ht.ne')]
    · have hu : p*(X/t)+q*(Y/t) = dual F p q / t := by
        unfold X Y dual
        ring
      rw [hu,div_pow,hh,supportSq]
      field_simp
  · rintro v ⟨x,y,hy,rfl⟩
    rw [supportSq,le_div_iff₀ hd]
    have h := certificate F p q x y
    nlinarith only [h,mul_le_mul_of_nonneg_left hy hr.le,
      sq_nonneg ((F.b*p-2*F.a*q)*x+(2*F.c*p-F.b*q)*y)]

theorem old_directions (x y : ℝ) :
    paint x y =
    ![((1:ℝ)*x+0*y)^2,((1/2:ℝ)*x+s/2*y)^2,((1/2:ℝ)*x+(-s/2)*y)^2] := by
  funext n
  fin_cases n <;> simp [paint] <;> ring

theorem data_23 {F : Form} (hd : disc F = 23) :
    red F = 4*F.c/23 ∧ green F = (F.c-F.b*s+3*F.a)/23 ∧
      blue F = (F.c+F.b*s+3*F.a)/23 := by
  simp only [red,green,blue,supportSq,hd,dual]
  refine ⟨by ring,?_,?_⟩
  · linear_combination (F.a/23)*ss
  · linear_combination (F.a/23)*ss

theorem ambiguity (F : Form) :
    (disc F = 23 ∧ green F = (9-s)/23 ∧ blue F = (9+s)/23) ↔
    F = principal ∨ F = other := by
  constructor
  · rintro ⟨hd,hg,hb⟩
    obtain ⟨_,h1,h2⟩ := data_23 hd
    have he : F.b = 1 := by
      apply mul_right_cancel₀ s_pos.ne'
      linarith only [h1,h2,hg,hb]
    have hf : F.c = 9-3*F.a := by linarith only [h1,h2,hg,hb]
    have hz : (F.a-1)*(F.a-2) = 0 := by
      unfold disc at hd
      rw [he,hf] at hd
      linarith only [hd]
    rcases F with ⟨a,b,c⟩
    change b = 1 at he
    change c = 9-3*a at hf
    change (a-1)*(a-2) = 0 at hz
    rcases mul_eq_zero.mp hz with h|h
    · left
      have : a = 1 := sub_eq_zero.mp h
      subst a b c
      norm_num [principal]
    · right
      have : a = 2 := sub_eq_zero.mp h
      subst a b c
      norm_num [other]
  · rintro (rfl|rfl)
    · have hd : disc principal = 23 := by norm_num [principal,disc]
      obtain ⟨_,hg,hb⟩ := data_23 hd
      refine ⟨hd,?_,?_⟩ <;> simp only [hg,hb] <;> simp [principal] <;> ring
    · have hd : disc other = 23 := by norm_num [other,disc]
      obtain ⟨_,hg,hb⟩ := data_23 hd
      refine ⟨hd,?_,?_⟩ <;> simp only [hg,hb] <;> simp [other] <;> ring

theorem distinguish : red principal = 24/23 ∧ red other = 12/23 := by
  norm_num [red,principal,other,supportSq,dual,disc]

theorem partner (F : Form) (x y : ℝ) :
    val F (3*y) x = 3 * val ⟨F.c/3,F.b,3*F.a⟩ x y := by
  simp [val]
  ring

#print axioms attained
#print axioms old_directions
#print axioms ambiguity
#print axioms distinguish
#print axioms partner
end FieldTarget.CylinderThesis.Ellipse
