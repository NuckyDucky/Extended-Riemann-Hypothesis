import PaintPath

/-!
Three turns close. The ordered cubic retains the middle direction.
The signed j-components have precisely the old three squared readings.
-/
noncomputable section
namespace FieldTarget.Spire.Triangle
open FieldTarget.CylinderThesis.Triad (paint s ss mass total)
open Second

def u (x y : ℝ) : H := ⟨0,0,x,y⟩
def v (x y : ℝ) := u ((-x-s*y)/2) ((s*x-y)/2)
def w (x y : ℝ) := u ((-x+s*y)/2) ((-s*x-y)/2)
def areaPart (x y : ℝ) : H := ⟨3*(x^2+y^2)/2,s*(x^2+y^2)/2,0,0⟩
def cubic (x y : ℝ) := u x y * v x y * w x y

theorem colors (x y : ℝ) :
    paint x y = ![(u x y).imJ^2,(v x y).imJ^2,(w x y).imJ^2] := by
  funext i
  fin_cases i <;> simp [paint,v,w,u] <;> ring

theorem closed (x y : ℝ) : u x y + v x y + w x y = 0 := by
  apply Quaternion.ext <;> simp [u,v,w] <;> ring

theorem square (x y : ℝ) : u x y * u x y = (-(x^2+y^2)) • (1:H) := by
  apply Quaternion.ext <;> simp [u] <;> ring

theorem equal_lengths (x y : ℝ) : w x y * w x y = u x y * u x y := by
  rw [w,square,square]
  congr 2
  linear_combination (x^2+y^2)/4 * ss

theorem quadratic (x y : ℝ) :
    u x y * v x y + (u x y + v x y) * w x y = areaPart x y := by
  apply Quaternion.ext <;> simp [areaPart,u,v,w]
  · linear_combination ((x^2+y^2)/4)*ss
  · ring

theorem second (x y : ℝ) :
    stroke (u x y) * stroke (v x y) * stroke (w x y) = jet 1 0 (areaPart x y) := by
  rw [stroke_eq,Second.append,zero_add,Second.append,closed,quadratic]

/-- Only the two outer squares need to agree. -/
theorem middle {A B C : H} (hc : A+B+C = 0) (he : C*C = A*A) :
    A*B*C = A*A*B := by
  have hb : B = -A-C := by
    apply sub_eq_zero.mp
    convert hc using 1
    abel
  rw [hb]
  calc
    _ = -(A*A*C) - A*(C*C) := by noncomm_ring
    _ = _ := by rw [he];noncomm_ring

theorem third (x y : ℝ) : cubic x y = (-(x^2+y^2)) • v x y := by
  rw [cubic,middle (closed x y) (equal_lengths x y),square,smul_mul_assoc,one_mul]

theorem signed_green (x y : ℝ) :
    (cubic x y).imJ^2 = mass (paint x y)^2 * paint x y 1 := by
  rw [third,total,colors]
  rw [Quaternion.imJ_smul,smul_eq_mul,mul_pow,neg_sq]
  rfl

theorem invert (x y : ℝ) :
    ((cubic x y).imJ-s*(cubic x y).imK,
      s*(cubic x y).imJ+(cubic x y).imK) =
      (2*(x^2+y^2)*x,2*(x^2+y^2)*y) := by
  rw [third]
  apply Prod.ext <;> simp [v,u]
  · linear_combination ((x^2+y^2)*x/2)*ss
  · linear_combination ((x^2+y^2)*y/2)*ss

theorem recover {x y a b : ℝ}
    (h : cubic x y = cubic a b) (he : (areaPart x y).re = (areaPart a b).re) :
    x = a ∧ y = b := by
  have hr : x^2+y^2 = a^2+b^2 := by
    simp only [areaPart] at he
    linarith
  have hi := invert x y
  rw [h,invert,← hr] at hi
  by_cases hz : x^2+y^2 = 0
  · have hp : ∀ m n : ℝ, m^2+n^2 = 0 → m = 0 ∧ n = 0 := by
      intro m n heq
      constructor
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg n])
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg m])
    obtain ⟨hx,hy⟩ := hp x y hz
    obtain ⟨ha,hb⟩ := hp a b (hr.symm.trans hz)
    exact ⟨hx.trans ha.symm,hy.trans hb.symm⟩
  have hn : 2*(x^2+y^2) ≠ 0 := mul_ne_zero two_ne_zero hz
  exact ⟨mul_left_cancel₀ hn (congrArg Prod.fst hi.symm),
    mul_left_cancel₀ hn (congrArg Prod.snd hi.symm)⟩

#print axioms colors
#print axioms second
#print axioms middle
#print axioms third
#print axioms recover
end FieldTarget.Spire.Triangle
