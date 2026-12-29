import LibrarianHelixCode29

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward
open Finset ArithmeticFunction
variable {d m : ℕ}

def radius (d m : ℕ) := 4096*(m+1)*W d
def scaleNum (d m : ℕ) := W d * radius d m
def origin (d m : ℕ) : Point d := fun i => 3*(scaleNum d m / (3*pad i))

theorem W_pos (d : ℕ) : 0 < W d := by unfold W; positivity

theorem origin_bound (hd : 2 ≤ d) (m : ℕ) (i : Fin d) :
    origin d m i ≤ 262144*(m+1)*d^2 := by
  have h : 2^bits d ≤ 2*d := by
    unfold bits
    rw [pow_succ]
    have := Nat.log2_self_le (show d-1 ≠ 0 by omega)
    omega
  have hw : W d ≤ 64*d^2 := by
    have hh := Nat.pow_le_pow_left h 2
    rw [← pow_mul, mul_comm (bits d), pow_mul] at hh
    unfold W
    simp only [show (2:ℕ)^2 = 4 by decide] at hh
    nlinarith
  have hp := (pad_bounds i).1
  have hw0 := W_pos d
  have lo := Nat.div_mul_le_self (scaleNum d m) (3*pad i)
  calc
    origin d m i ≤ radius d m := by
      apply le_of_mul_le_mul_right _ (show 0 < pad i by omega)
      unfold origin
      rw [mul_comm 3, mul_assoc]
      exact lo.trans (by unfold scaleNum; rw [mul_comm (W d)]; exact Nat.mul_le_mul_left _ hp)
    _ ≤ _ := by
      unfold radius
      exact (Nat.mul_le_mul_left (4096*(m+1)) hw).trans_eq (by ring)

theorem coordinate_bounds {j : Point d} (hj : Within (origin d m) j m) (i : Fin d) :
    2048*(m+1)*W d ≤ 1+j i ∧
    |(scaleNum d m : ℤ) - (1+(j i : ℤ))*pad i| * 512 ≤ 1+(j i : ℤ) := by
  obtain ⟨lo,hi⟩ := hj i
  unfold origin at lo hi
  obtain ⟨hp,hq⟩ := pad_bounds i
  have hw := W_pos d
  have hd : 0 < 3*pad i := by omega
  have upper := Nat.div_mul_le_self (scaleNum d m) (3*pad i)
  have lower := Nat.mod_add_div (scaleNum d m) (3*pad i)
  have rem := Nat.mod_lt (scaleNum d m) hd
  have h₁ : scaleNum d m ≤ (1+j i)*pad i + (m+3)*pad i := by
    have h := Nat.mul_le_mul_right (pad i) lo
    nlinarith
  have h₂ : (1+j i)*pad i ≤ scaleNum d m + (m+3)*pad i := by
    have h := Nat.mul_le_mul_right (pad i) hi
    nlinarith
  have herr : 512*((m+3)*pad i) ≤ 2048*(m+1)*W d := by
    have h := Nat.mul_le_mul_left (m+1) (show 3*pad i ≤ 4*W d by omega)
    nlinarith
  have large : 2048*(m+1)*W d ≤ 1+j i := by
    have h := Nat.mul_le_mul_left (1+j i) (show 3*pad i ≤ 4*W d by omega)
    have g := Nat.mul_le_mul_left (m+3) (show 3*pad i ≤ 4*W d by omega)
    have a : 3*(scaleNum d m) ≤ 4*(1+j i)*W d + 4*(m+3)*W d := by nlinarith
    apply le_of_mul_le_mul_right _ hw
    unfold scaleNum radius at a
    have he := Nat.mul_le_mul_right (W d) (show 4*(m+3) ≤ 4096*(m+1)*W d by
      nlinarith [Nat.mul_le_mul_left (m+1) (show 1 ≤ W d from hw)])
    nlinarith only [a,he]
  refine ⟨large,?_⟩
  have g₁ : (scaleNum d m : ℤ) ≤ (1+(j i : ℤ))*pad i + ((m:ℤ)+3)*pad i := by
    exact_mod_cast h₁
  have g₂ : (1+(j i : ℤ))*pad i ≤ (scaleNum d m : ℤ) + ((m:ℤ)+3)*pad i := by
    exact_mod_cast h₂
  have h : |(scaleNum d m : ℤ) - (1+(j i : ℤ))*pad i| ≤ ((m:ℤ)+3)*pad i :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have hl : (512:ℤ)*(((m:ℤ)+3)*pad i) ≤ 1+(j i : ℤ) := by exact_mod_cast herr.trans large
  linarith only [h,hl]

theorem pair_scale {j : Point d} (hj : Within (origin d m) j m) (i l : Fin d) :
    512*(scaleNum d m : ℤ) ≤ (1+(j i : ℤ))*(1+(j l : ℤ)) := by
  have h := Nat.mul_le_mul (coordinate_bounds hj i).1 (coordinate_bounds hj l).1
  have h₁ := Nat.mul_le_mul_left (2048*(m+1)*W d)
    (show 1024*W d ≤ 2048*(m+1)*W d by nlinarith)
  have h₂ : 512*scaleNum d m ≤ (1+j i)*(1+j l) := by
    unfold scaleNum radius
    refine le_trans ?_ (h₁.trans h)
    apply le_of_eq; ring
  exact_mod_cast h₂

#print axioms W_pos
#print axioms origin_bound
#print axioms coordinate_bounds
#print axioms pair_scale
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Forward
end
