import TurnDifference
import PaintPath

/-!
Plot three consecutive levels a full turn apart and close by a chord.
Reversing the vertices leaves the energy fixed and negates the area. The
two dual-number tags in Second store twice the quadratic coefficient.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnDifference
open FieldTarget.Spire.Second PrimeHorn.Planimeter Finset

def points (f : ℕ → ℝ) (n k : ℕ) : ℝ × ℝ := ((8^k*n:ℕ),f (8^k*n))

def value (f : ℕ → ℝ) (n : ℕ) :=
  f (8*n) - f n - (f (64*n) - f (8*n))/8

theorem value_eq (f : ℕ → ℝ) (n : ℕ) :
    (value f n:ℂ) = read (fun m => (f m:ℂ)) 1 n := by
  rw [one,value]
  push_cast
  rfl

theorem above_chord (f : ℕ → ℝ) (n : ℕ) :
    f (8*n) - (8*f n + f (64*n))/9 = (8/9)*value f n := by
  unfold value
  ring

theorem area (f : ℕ → ℝ) (n : ℕ) :
    closedArea (points f n) 2 = -28*(n:ℝ)*value f n := by
  norm_num [closedArea,sum_range_succ,edge,points,value]
  ring

theorem paint (f : ℕ → ℝ) (n : ℕ) :
    loop (points f n) 2 =
      jet 1 0 ⟨energy (points f n) 2 / 2,-56*(n:ℝ)*value f n,0,0⟩ := by
  rw [planimeter,coeff,area]
  congr 2
  ring

theorem opposite_area (z : Path) :
    closedArea (fun k => z (2-k)) 2 = -closedArea z 2 := by
  norm_num [closedArea,sum_range_succ,edge]
  ring

theorem opposite_energy (z : Path) :
    energy (fun k => z (2-k)) 2 = energy z 2 := by
  norm_num [energy,sum_range_succ,FieldTarget.Spire.Second.cost]
  ring

theorem pure_reading (f : ℕ → ℝ) (n : ℕ) :
    let z := points f n
    loop z 2 - loop (fun k => z (2-k)) 2 =
      jet 0 0 ⟨0,-112*(n:ℝ)*value f n,0,0⟩ := by
  dsimp only
  apply sub_eq_iff_eq_add.mpr
  rw [planimeter,planimeter,jet_add,coeff,coeff,opposite_energy,opposite_area,area]
  simp only [zero_add]
  congr 1
  apply Quaternion.ext <;> simp
  ring

#print axioms value_eq
#print axioms above_chord
#print axioms area
#print axioms paint
#print axioms pure_reading
end FieldTarget.CylinderThesis.TurnDifference
