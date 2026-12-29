import Mathlib

namespace OrbAudit.Torus
open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
abbrev Vec := Fin 2 → ℤ

def H2 (x : Vec) : ℤ := 2 * x 0 ^ 2 + 3 * x 0 * x 1 + 4 * x 1 ^ 2

def R (a b : ℤ) : Mat := !![a + 2*b, 4*b; -2*b, a-b]
def S (m c : ℤ) : Mat := !![2*m, 3*m + 2*c; c, -2*m]

theorem R_form (a b : ℤ) (x : Vec) :
    H2 (R a b *ᵥ x) = (R a b).det * H2 x := by
  simp [H2, R, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

theorem S_form (m c : ℤ) (x : Vec) :
    H2 (S m c *ᵥ x) = -(S m c).det * H2 x := by
  simp [H2, S, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

theorem S_square (m c : ℤ) :
    S m c ^ 2 = (-(S m c).det) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, pow_two, det_fin_two] <;> ring

def parity (x : Vec) : ZMod 2 × ZMod 2 := (x 0, x 1)

theorem R_preserves (a b : ℤ) (h : Odd (R a b).det) (x : Vec) :
    parity (R a b *ᵥ x) = parity x := by
  have lemmaR : ∀ a b u v : ZMod 2,
      (a+2*b)*(a-b) - 4*b*(-2*b) = 1 →
      ((a+2*b)*u + 4*b*v, -2*b*u + (a-b)*v) = (u,v) := by decide +kernel
  have hd := h.intCast_zmod_two
  rw [det_fin_two] at hd
  change (((a+2*b)*(a-b) - 4*b*(-2*b) : ℤ) : ZMod 2) = 1 at hd
  simp only [parity, mulVec, dotProduct, Fin.sum_univ_two]
  change ((((a+2*b)*x 0 + 4*b*x 1 : ℤ) : ZMod 2), ((-2*b*x 0 + (a-b)*x 1 : ℤ) : ZMod 2)) = parity x
  push_cast at hd ⊢
  exact lemmaR a b (x 0) (x 1) hd

theorem S_reverses (m c : ℤ) (h : Odd (S m c).det) (x : Vec) :
    parity (S m c *ᵥ x) = (parity x).swap := by
  have lemmaS : ∀ m c u v : ZMod 2,
      2*m*(-2*m) - (3*m+2*c)*c = 1 →
      (2*m*u + (3*m+2*c)*v, c*u + -2*m*v) = (v,u) := by decide +kernel
  have hd := h.intCast_zmod_two
  rw [det_fin_two] at hd
  change ((2*m*(-2*m) - (3*m+2*c)*c : ℤ) : ZMod 2) = 1 at hd
  simp only [parity, mulVec, dotProduct, Fin.sum_univ_two]
  change (((2*m*x 0 + (3*m+2*c)*x 1 : ℤ) : ZMod 2), ((c*x 0 + -2*m*x 1 : ℤ) : ZMod 2)) = (parity x).swap
  push_cast at hd ⊢
  exact lemmaS m c (x 0) (x 1) hd

def A (x y : ℤ) : ℤ := x^2 + x*y + 6*y^2
def B (x y : ℤ) : ℤ := 2*x^2 + x*y + 3*y^2

theorem even_first (t v : ℤ) : H2 ![2*t, v] = 2 * B (v+t) (-t) := by
  simp [H2, B]
  ring

theorem even_second (u y : ℤ) : H2 ![u, 2*y] = 2 * A (u+y) y := by
  simp [H2, A]
  ring

theorem positive_fails : H2 ![2*1, 0] = 8 ∧ 2 * B (0+1) 1 = 12 ∧
    H2 ![2*1, 0] ≠ 2 * B (0+1) 1 := by decide +kernel

#print axioms even_first
#print axioms even_second
#print axioms positive_fails
#print axioms R_form
#print axioms S_form
#print axioms S_square
#print axioms R_preserves
#print axioms S_reverses
end OrbAudit.Torus
namespace OrbAudit.Torus
open Matrix
def K : Mat := !![3,8;-4,-3]
theorem bracket (m c n d : ℤ) :
    S m c * S n d - S n d * S m c = (m*d-c*n) • K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S,K,mul_apply,Fin.sum_univ_two] <;> ring
theorem quarter : K ^ 2 = (-23:ℤ) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [K,sq,mul_apply,Fin.sum_univ_two]
theorem area (m c n d : ℤ) :
    (S m c * S n d).trace^2 + 23*(m*d-c*n)^2 =
      4*(S m c).det*(S n d).det := by
  simp [S,trace,det_fin_two,mul_apply,Fin.sum_univ_two]
  ring
theorem separation (m c n d : ℤ) (x : Vec) :
    H2 ((S m c * S n d - S n d * S m c) *ᵥ x) =
      23*(m*d-c*n)^2 * H2 x := by
  rw [bracket]
  simp [H2,K,mulVec,dotProduct,Fin.sum_univ_two]
  ring
end OrbAudit.Torus
#print axioms OrbAudit.Torus.bracket
#print axioms OrbAudit.Torus.quarter
#print axioms OrbAudit.Torus.area
#print axioms OrbAudit.Torus.separation
