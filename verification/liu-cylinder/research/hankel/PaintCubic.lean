import PaintTriangle
import PaintOrders

/-!
The entry of the third superdiagonal is the ordered third coefficient.
For three equally spaced strokes it contains the scale as well as the direction.
-/
noncomputable section
namespace FieldTarget.Spire.Orders

theorem term_add (N k : ℕ) (a b : H) :
    term N k (a+b) = term N k a + term N k b := by
  ext i j : 1
  simp only [term, Matrix.of_apply, Matrix.add_apply]
  split <;> simp

def three (N : ℕ) (a b c : H) :=
  (1 + term N 1 a) * (1 + term N 1 b) * (1 + term N 1 c)

theorem three_formula (N : ℕ) (a b c : H) :
    three N a b c =
    1 + term N 1 (a+b+c) + term N 2 (a*b + (a+b)*c) + term N 3 (a*b*c) := by
  simp only [three,add_mul,mul_add,one_mul,mul_one,times,term_add]
  abel

theorem third_entry (a b c : H) : three 4 a b c 0 3 = a*b*c := by
  rw [three_formula]
  simp [term]

end FieldTarget.Spire.Orders

namespace FieldTarget.Spire.Triangle
open Orders Wind
open FieldTarget.CylinderThesis.Triad (ss)

theorem read_three (x y : ℝ) (N : ℕ) :
    three N (u x y) (v x y) (w x y) =
    1 + term N 2 (areaPart x y) + term N 3 (cubic x y) := by
  rw [three_formula,closed,quadratic,(term_zero_iff N 1 0).mpr (Or.inr rfl),add_zero]
  rfl

theorem third_size (x y : ℝ) :
    (cubic x y).imJ^2 + (cubic x y).imK^2 = (x^2+y^2)^3 := by
  rw [third]
  simp [u,v]
  linear_combination ((x^2+y^2)^3/4)*ss

theorem cubic_injective {x y a b : ℝ} (h : cubic x y = cubic a b) :
    x = a ∧ y = b := by
  have hr := third_size x y
  rw [h,third_size] at hr
  have hn : a^2+b^2 = x^2+y^2 :=
    (pow_left_inj₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp hr
  apply recover h
  simp only [areaPart, hn]

def frameThird (Y : ℝ) (z : State) :=
  three 4 (u (Recursive.readJ Y z.1) (Recursive.readJ Y z.2))
    (v (Recursive.readJ Y z.1) (Recursive.readJ Y z.2))
    (w (Recursive.readJ Y z.1) (Recursive.readJ Y z.2)) 0 3

theorem dottie {Y : ℝ} (hy : Y ≠ 0) (a b c d e f : ℝ)
    (hf : step (param Y) (point Y a b c) = point Y a b c)
    (hg : step (param Y) (point Y d e f) = point Y d e f) (n m : ℕ)
    (hr : (Recursive.painted Y (point Y a b c) n).1.fst.re =
      (Recursive.painted Y (point Y d e f) m).1.fst.re)
    (hc : frameThird Y (Recursive.painted Y (point Y a b c) n) =
      frameThird Y (Recursive.painted Y (point Y d e f) m)) :
    point Y a b c = point Y d e f := by
  simp only [frameThird, third_entry] at hc
  obtain ⟨hj,hk⟩ := cubic_injective hc
  have h := Recursive.ring hy a b c hf n
  simp only [Recursive.readFrame, hr, hj, hk] at h
  exact h.symm.trans (Recursive.ring hy d e f hg m)

#print axioms Orders.three_formula
#print axioms Orders.third_entry
#print axioms read_three
#print axioms third_size
#print axioms cubic_injective
#print axioms dottie
end FieldTarget.Spire.Triangle
