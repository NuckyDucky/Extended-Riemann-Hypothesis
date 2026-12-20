import PaintTriangle

/-!
An ordered rectangle for each sample. Positive and negative normals are
the old second and third colors of the triangle. The rectangles close
before concatenation. The arithmetic inputs are arbitrary real numbers.
-/
noncomputable section
namespace FieldTarget.Spire.Block
open Second
open FieldTarget.CylinderThesis.Triad (s ss s_pos)

def base (x : ℝ) : H := ⟨0,x,0,0⟩
def side (y : ℝ) : H := ⟨0,0,s*y/2,|y|/2⟩
def ink (E L D : ℝ) : H := ⟨E,0,-L,s*D⟩
def tile (x y : ℝ) : R :=
  stroke (base x) * stroke (side y) * stroke (-base x) * stroke (-side y)

theorem plus_normal {y : ℝ} (hy : 0 ≤ y) :
    I * side y = Triangle.v y 0 := by
  apply Quaternion.ext <;> simp [side,I,Triangle.v,Triangle.u,abs_of_nonneg hy]
  ring

theorem minus_normal {y : ℝ} (hy : y ≤ 0) :
    I * side y = Triangle.w (-y) 0 := by
  apply Quaternion.ext <;> simp [side,I,Triangle.w,Triangle.u,abs_of_nonpos hy]
  ring

theorem tile_eq (x y : ℝ) :
    tile x y = jet 1 0 (ink (x^2+y^2) (x*|y|) (x*y)) := by
  rw [tile,stroke_eq,Second.append,Second.append,Second.append]
  congr 1
  · abel
  · apply Quaternion.ext <;> simp [base,side,ink]
    · linear_combination (y^2/4)*ss + (1/4)*sq_abs y
    all_goals ring

theorem merge (e l d f m n : ℝ) :
    jet 1 0 (ink e l d) * jet 1 0 (ink f m n) =
      jet 1 0 (ink (e+f) (l+m) (d+n)) := by
  rw [jet_mul]
  simp only [one_mul,mul_one,mul_zero,add_zero]
  congr 1
  apply Quaternion.ext <;> simp [ink] <;> ring

variable {ι : Type} (x y : ι → ℝ)
def integrate (is : List ι) : R := (is.map fun i => tile (x i) (y i)).prod

theorem ordered (is : List ι) :
    integrate x y is =
      jet 1 0 (ink (is.map (fun i => x i^2+y i^2)).sum
        (is.map (fun i => x i*|y i|)).sum (is.map (fun i => x i*y i)).sum) := by
  induction is with
  | nil =>
    have hh : ink 0 0 0 = 0 := by apply Quaternion.ext <;> simp [ink]
    simp [integrate,hh,jet_one]
  | cons i is ih =>
    simp only [integrate,List.map_cons,List.prod_cons,List.sum_cons] at ih ⊢
    rw [tile_eq,ih,merge]

theorem fin (S : Finset ι) :
    integrate x y S.toList =
      jet 1 0 (ink (∑ i ∈ S, (x i^2+y i^2)) (∑ i ∈ S, x i*|y i|) (∑ i ∈ S, x i*y i)) := by
  rw [ordered]
  simp only [Finset.sum_map_toList]

theorem read (E L D : ℝ) :
    (ink E L D).re = E ∧ -(ink E L D).imJ = L ∧ (ink E L D).imK / s = D := by
  have hp := s_pos.ne'
  simp [ink, mul_div_cancel_left₀ _ hp]

#print axioms plus_normal
#print axioms minus_normal
#print axioms tile_eq
#print axioms ordered
#print axioms fin
#print axioms read
end FieldTarget.Spire.Block
