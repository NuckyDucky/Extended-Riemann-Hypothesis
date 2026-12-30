import PerrinFrame
/-! Relative action of a three by three circulant on the sum-zero plane.
See LiuTriplet.lean (Triplet.cubic) for the difference norm, and PF.frame.
The orientation operator, restriction and integral action are given explicitly. -/
namespace Plane23
open Matrix
open scoped Quaternion
local instance : DecidableEq (Fin 2) := instDecidableEqFin 2
local instance : DecidableEq (Fin 3) := instDecidableEqFin 3
variable {A : Type*} [CommRing A]

def energy (a b c : A) := a^2+b^2+c^2-a*b-b*c-c*a
def circ (a b c : A) : Matrix (Fin 3) (Fin 3) A := !![a,b,c;c,a,b;b,c,a]
def plane (a b c : A) : Matrix (Fin 2) (Fin 2) A := !![a-c,b-c;c-b,a-b]
def lift (x y : A) : Fin 3 → A := ![x,y,-x-y]

theorem restrict (a b c x y : A) :
    circ a b c *ᵥ lift x y =
      lift ((plane a b c *ᵥ ![x,y]) 0) ((plane a b c *ᵥ ![x,y]) 1) := by
  funext i
  fin_cases i <;> simp [circ,lift,plane,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem factor (a b c : A) :
    (circ a b c).det = (a+b+c)*energy a b c ∧ (plane a b c).det = energy a b c := by
  constructor <;> simp [circ,plane,Matrix.det_fin_three,Matrix.det_fin_two,energy]
  <;> ring

theorem relative (a b c t : A) :
    plane (a+t) (b+t) (c+t) = plane a b c ∧
    energy (a+t) (b+t) (c+t) = energy a b c ∧
    energy c a b = energy a b c ∧ energy a c b = energy a b c := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [plane,energy] <;> ring

theorem quaternion (a b c : A) :
    -(PF.frame a b c * PF.frame a b c).re = 2*energy a b c := by
  simp [PF.frame,energy]
  ring

def rot (x : Fin 3 → A) : Fin 3 → A := ![x 2,x 0,x 1]
def ref (x : Fin 3 → A) : Fin 3 → A := ![x 0,x 2,x 1]
def orient (x : Fin 3 → A) := rot x - rot (rot x)
def project3 (x : Fin 3 → A) := 2 • x - rot x - rot (rot x)

theorem symmetry (x : Fin 3 → A) :
    rot (rot (rot x)) = x ∧ ref (ref x) = x ∧ ref (rot (ref x)) = rot (rot x) ∧
    project3 (rot x) = rot (project3 x) ∧ project3 (ref x) = ref (project3 x) ∧
    ref (orient x) = -orient (ref x) ∧ orient (orient x) = -project3 x := by
  repeat' first | constructor | (funext i; fin_cases i <;>
    simp [ref,rot,orient,project3,two_smul] <;> ring!)

noncomputable def imag (x : Fin 3 → ℝ) := (Real.sqrt 3)⁻¹ • orient x

theorem imaginary (x : Fin 3 → ℝ) (hx : x 0+x 1+x 2=0) :
    imag x 0+imag x 1+imag x 2=0 ∧ imag (imag x) = -x ∧
    ref (imag x) = -imag (ref x) := by
  have s : (Real.sqrt 3)⁻¹^2 = 1/3 := by rw [inv_pow,Real.sq_sqrt (by norm_num)]; ring
  refine ⟨by simp [imag,orient,rot]; ring, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [imag,orient,rot]
    · linear_combination (Real.sqrt 3)⁻¹^2 * hx - 3*x 0*s
    · linear_combination (Real.sqrt 3)⁻¹^2 * hx - 3*x 1*s
    · linear_combination (Real.sqrt 3)⁻¹^2 * hx - 3*x 2*s
  · funext i
    fin_cases i <;> simp [imag,ref,orient,rot] <;> ring
end Plane23
