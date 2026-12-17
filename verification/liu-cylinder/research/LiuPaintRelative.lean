import LiuPaintBlock

/-! A relative sign comes from comparing Liu's standard-character
matrix with the one obtained by inverting its first group label.
The two labels use a common frame. Individual Frobenius classes need
not come with a common frame. Powers of one element do. -/
noncomputable section
namespace FieldTarget.PaintBlock
open PrimeHorn.InnerPaint

def direction (g : S) : ℤ := (raw g).imJ / 3

theorem exact_direction : ∀ g : S, (raw g).imJ = 3 * direction g := by decide +kernel

theorem inversion_difference : ∀ g h : S,
    s3StandardTrace (g⁻¹ * h) - s3StandardTrace (g * h) =
      3 * direction g * direction h := by decide +kernel

theorem common_labels (a g h : S) :
    direction (a * g * a⁻¹) * direction (a * h * a⁻¹) = direction g * direction h := by
  have hc : ∀ x y : S, direction (x * y * x⁻¹) =
      (Equiv.Perm.sign x : ℤ) * direction y := by decide +kernel
  have hs : ∀ x : S, (Equiv.Perm.sign x : ℤ)^2 = 1 := by decide +kernel
  rw [hc,hc]
  linear_combination direction g * direction h * hs a

theorem frame_matters :
    let τ : S := Equiv.swap 1 2
    τ * rot * τ⁻¹ = rot⁻¹ ∧ s3StandardTrace rot = s3StandardTrace (rot⁻¹) ∧
    direction rot * direction rot = 1 ∧ direction rot * direction (τ * rot * τ⁻¹) = -1 := by
  decide +kernel

theorem rank_one (x y : S → ℝ) :
    (∑ g, ∑ h, x g * y h *
      ((s3StandardTrace (g⁻¹ * h) : ℝ) - (s3StandardTrace (g * h) : ℝ))) =
    3 * (∑ g, x g * (direction g : ℝ)) * (∑ h, y h * (direction h : ℝ)) := by
  rw [show 3 * (∑ g, x g * (direction g : ℝ)) =
      ∑ g, 3 * (x g * (direction g : ℝ)) from Finset.mul_sum _ _ _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : (s3StandardTrace (g⁻¹ * h) : ℝ) - (s3StandardTrace (g * h) : ℝ) =
      3 * (direction g : ℝ) * (direction h : ℝ) := by exact_mod_cast inversion_difference g h
  rw [e]
  ring

/-- Nick's archived two-product scalar identity, in the χ convention. -/
theorem scalar_pair : ∀ g h : S, s3StandardTrace g * s3StandardTrace h =
    s3StandardTrace (g * h) + (Equiv.Perm.sign h : ℤ) * s3StandardTrace (g * h⁻¹) := by
  decide +kernel

def flip : S := Equiv.swap 1 2

/-- Both readings already used by the cylinder (g and gτ) supply a
four-coordinate Gram decomposition on the full group. -/
theorem four_marks : ∀ g h : S, 2 * s3StandardTrace (g⁻¹ * h) =
    s3StandardTrace g * s3StandardTrace h + 3 * direction g * direction h +
    s3StandardTrace (g * flip) * s3StandardTrace (h * flip) +
    3 * direction (g * flip) * direction (h * flip) := by decide +kernel

def moment (x : S → ℝ) (f : S → ℤ) := ∑ g, x g * (f g : ℝ)
def form (x y : S → ℝ) :=
  ∑ g, ∑ h, x g * y h * (s3StandardTrace (g⁻¹ * h) : ℝ)

theorem four_squares (x : S → ℝ) :
    2 * form x x = (moment x s3StandardTrace)^2 + 3 * (moment x direction)^2 +
      (moment x (fun g => s3StandardTrace (g * flip)))^2 +
      3 * (moment x (fun g => direction (g * flip)))^2 := by
  have aux (f : S → ℤ) :
      (moment x f)^2 = ∑ g, ∑ h, x g * x h * ((f g : ℝ) * (f h : ℝ)) := by
    rw [moment,pow_two,Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  simp only [form,aux,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  have hq := congrArg (fun n : ℤ => (n : ℝ)) (four_marks g h)
  push_cast at hq
  linear_combination x g * x h * hq

/-- For two powers of a single element the comparison is already
intrinsic to its conjugacy class. -/
theorem adjacent (g : S) (j : ℕ) :
    s3StandardTrace (g^j) - s3StandardTrace (g^(j+2)) =
      3 * direction g * direction (g^(j+1)) := by
  have h := inversion_difference g (g^(j+1))
  rw [← pow_succ', pow_succ' g j, inv_mul_cancel_left] at h
  rw [← pow_succ' g j] at h
  exact h

theorem adjacent23
    (g : Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField) (j : ℕ) :
    discriminant23StandardTrace (g^j) - discriminant23StandardTrace (g^(j+2)) =
      3 * direction (discriminant23GaloisPermutation g) *
        direction (discriminant23GaloisPermutation (g^(j+1))) := by
  simp only [discriminant23StandardTrace,map_pow]
  exact adjacent _ _

theorem turn_sequence :
    ∀ g : S, s3StandardTrace g = -1 →
      (direction g * direction g, direction g * direction (g^2), direction g * direction (g^3)) =
        (1,-1,0) := by decide +kernel

end FieldTarget.PaintBlock
end
#print axioms FieldTarget.PaintBlock.inversion_difference
#print axioms FieldTarget.PaintBlock.rank_one
#print axioms FieldTarget.PaintBlock.common_labels
#print axioms FieldTarget.PaintBlock.adjacent23
#print axioms FieldTarget.PaintBlock.turn_sequence
#print axioms FieldTarget.PaintBlock.four_marks
#print axioms FieldTarget.PaintBlock.four_squares
