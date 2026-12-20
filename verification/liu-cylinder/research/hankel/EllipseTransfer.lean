import EllipseCycle
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.Prime.Int

/-!
An index-p lattice can be recognized with one determinant. Two distinct
isotropic directions cover a nondegenerate binary quadratic zero set modulo p.
The overlap is exactly p times the ambient lattice. All identities below
are over the integers, including the two divisibility tests.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open Set

def cross (a b : Grid) : ℤ := a.1*b.2-a.2*b.1
def cols (a b v : Grid) : Grid := (a.1*v.1+b.1*v.2,a.2*v.1+b.2*v.2)
def unitX : Grid := (1,0)

theorem left_cross (a b v : Grid) : cross (cols a b v) b = cross a b * v.1 := by
  simp only [cols,cross]
  ring
theorem right_cross (a b v : Grid) : cross a (cols a b v) = cross a b * v.2 := by
  simp only [cols,cross]
  ring
theorem pluecker (a b v w : Grid) :
    cross a b * cross v w = cross a v * cross b w + cross a w * cross v b := by
  simp only [cross]
  ring
theorem cramer (a b v : Grid) :
    cols a b (cross v b,cross a v) = scale (cross a b) v := by
  apply Prod.ext <;> simp only [cols,scale,cross] <;> ring

theorem inject_cols {p : ℤ} (hp : p ≠ 0) {a b : Grid} (hab : cross a b = p) :
    Function.Injective (cols a b) := by
  intro v w hw
  have h₁ := congrArg (fun u => cross u b) hw
  have h₂ := congrArg (cross a) hw
  simp only [left_cross,right_cross,hab] at h₁ h₂
  exact Prod.ext (mul_left_cancel₀ hp h₁) (mul_left_cancel₀ hp h₂)

theorem solve_cols {p : ℤ} (hp : Prime p) {a b g v : Grid}
    (hab : cross a b = p) (hs : ¬p ∣ cross a g) (hv : p ∣ cross a v) :
    ∃ w, cols a b w = v := by
  have h₁ : p ∣ cross a g * cross v b := by
    rw [pluecker,hab]
    exact dvd_add (dvd_mul_of_dvd_left hv _) (dvd_mul_right _ _)
  obtain ⟨x,hx⟩ := (hp.dvd_or_dvd h₁).resolve_left hs
  obtain ⟨y,hy⟩ := hv
  refine ⟨(x,y),scale_inj p hp.ne_zero ?_⟩
  have hf := cramer a b v
  rw [hx,hy,hab] at hf
  rw [← hf]
  apply Prod.ext <;> simp only [cols,scale] <;> ring

theorem on_lattice {p : ℤ} (hp : Prime p) {a b g : Grid} (hab : cross a b = p)
    (hs : ¬p ∣ cross a g) {P Q : Grid → ℤ}
    (hf : ∀ w, Q (cols a b w) = p * P w) (n : ℤ) (v : Grid) :
    v ∈ cols a b '' shell P n ↔ Q v = p*n ∧ p ∣ cross a v := by
  constructor
  · rintro ⟨w,(e : P w = n),rfl⟩
    exact ⟨by rw [hf,e],⟨w.2,by rw [right_cross,hab]⟩⟩
  · rintro ⟨he,hv⟩
    obtain ⟨w,rfl⟩ := solve_cols hp hab hs hv
    rw [hf] at he
    exact ⟨w,mul_left_cancel₀ hp.ne_zero he,rfl⟩

theorem reverse_sep {p : ℤ} {a g : Grid} (hs : ¬p ∣ cross a g) :
    ¬p ∣ cross g a := by
  rw [show cross g a = -cross a g by unfold cross; ring,dvd_neg]
  exact hs

theorem meet {p : ℤ} (hp : Prime p) {a g : Grid} (hs : ¬p ∣ cross a g) (v : Grid) :
    p ∣ cross a v ∧ p ∣ cross g v ↔ p ∣ v.1 ∧ p ∣ v.2 := by
  constructor
  · rintro ⟨ha,hg⟩
    have hx : p ∣ cross a g * v.1 := by
      rw [show cross a g * v.1 = g.1*cross a v - a.1*cross g v by unfold cross; ring]
      exact dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hg _)
    have hy : p ∣ cross a g * v.2 := by
      rw [show cross a g * v.2 = g.2*cross a v - a.2*cross g v by unfold cross; ring]
      exact dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hg _)
    exact ⟨(hp.dvd_or_dvd hx).resolve_left hs,(hp.dvd_or_dvd hy).resolve_left hs⟩
  · rintro ⟨hx,hy⟩
    constructor <;> exact dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)

def mixed (Q : Grid → ℤ) (u v : Grid) : ℤ := Q (u.1+v.1,u.2+v.2) - Q u - Q v
def Good (Q : Grid → ℤ) : Prop := Q = A ∨ Q = B

theorem discriminant_identity {Q : Grid → ℤ} (h : Good Q) (a g : Grid) :
    mixed Q a g ^ 2 + 23 * cross a g ^ 2 = 4 * Q a * Q g := by
  rcases h with rfl|rfl <;> simp only [mixed,A,B,cross] <;> ring

theorem quadratic_identity {Q : Grid → ℤ} (h : Good Q) (a g v : Grid) :
    mixed Q a g * (cross v g * cross a v) =
      cross a g ^ 2 * Q v - (cross v g ^ 2 * Q a + cross a v ^ 2 * Q g) := by
  rcases h with rfl|rfl <;> simp only [mixed,A,B,cross] <;> ring

theorem two_lines {Q : Grid → ℤ} (h : Good Q) {p : ℤ} (hp : Prime p) (h23 : ¬p ∣ 23)
    {a g v : Grid} (hs : ¬p ∣ cross a g) (ha : p ∣ Q a) (hg : p ∣ Q g) (hv : p ∣ Q v) :
    p ∣ cross a v ∨ p ∣ cross g v := by
  have hm : ¬p ∣ mixed Q a g := by
    intro e
    have hh : p ∣ 23 * cross a g ^ 2 := by
      rw [show 23 * cross a g ^ 2 = 4 * Q a * Q g - mixed Q a g ^ 2 from
        eq_sub_of_add_eq' (discriminant_identity h a g)]
      exact dvd_sub (dvd_mul_of_dvd_right hg _) (dvd_pow e (by decide))
    exact hs (hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hh).resolve_left h23))
  have hh : p ∣ mixed Q a g * (cross v g * cross a v) := by
    rw [quadratic_identity h]
    exact dvd_sub (dvd_mul_of_dvd_right hv _)
      (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hg _))
  rcases hp.dvd_or_dvd ((hp.dvd_or_dvd hh).resolve_left hm) with hv'|hv'
  · exact Or.inr (by rw [show cross g v = -cross v g by unfold cross;ring,dvd_neg]; exact hv')
  · exact Or.inl hv'

theorem transfer {Q P R : Grid → ℤ} (h : Good Q)
    (hP : ∀ n, (shell P n).Finite) (hR : ∀ n, (shell R n).Finite)
    {p : ℤ} (hp : Prime p) (h23 : ¬p ∣ 23)
    (a b g t : Grid) (hab : cross a b = p) (hgt : cross g t = p) (hs : ¬p ∣ cross a g)
    (hf : ∀ w, Q (cols a b w) = p * P w)
    (hk : ∀ w, Q (cols g t w) = p * R w) (n : ℤ) :
    reps Q (p*n) + (common p Q n).ncard = reps P n + reps R n := by
  have ha : p ∣ Q a := ⟨P unitX,by simpa [unitX,cols] using hf unitX⟩
  have hg : p ∣ Q g := ⟨R unitX,by simpa [unitX,cols] using hk unitX⟩
  refine count_images (cols a b) (cols g t) _ _ _ _
    (inject_cols hp.ne_zero hab) (inject_cols hp.ne_zero hgt) (hP n) (hR n) ?_ ?_
  · ext v
    rw [mem_union,on_lattice hp hab hs hf,on_lattice hp hgt (reverse_sep hs) hk]
    change _ ↔ Q v = p*n
    refine ⟨by tauto,fun hv => ?_⟩
    exact (two_lines h hp h23 hs ha hg ⟨n,hv⟩).imp (And.intro hv) (And.intro hv)
  · ext v
    rw [mem_inter_iff,on_lattice hp hab hs hf,on_lattice hp hgt (reverse_sep hs) hk]
    change _ ↔ Q v = p*n ∧ p ∣ v.1 ∧ p ∣ v.2
    rw [← meet hp hs]
    tauto

#print axioms meet
#print axioms two_lines
#print axioms transfer
end FieldTarget.CylinderThesis.Ellipse
