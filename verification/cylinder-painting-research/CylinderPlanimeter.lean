import Mathlib

/-! Finite polygon planimeter for the two oriented phase coordinates.
The radial cell interpolation and straight jump closure are distinguished.
This is not a bound on unsigned volume or on zeros. -/
namespace PrimeHorn.Planimeter
open Finset
open scoped BigOperators
noncomputable section

def edge (p q : ℝ × ℝ) : ℝ :=
  (p.1*q.2-p.2*q.1)/2

/-- Include an explicit straight closing chord. -/
def closedArea (z : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ range n, edge (z k) (z (k+1))) + edge (z n) (z 0)

/-- Symmetric mixed contribution from the two projected corner motions. -/
def mixedEdge (a b a' b' : ℝ × ℝ) : ℝ := edge a b' + edge b a'

theorem superposed_edge (t : ℝ) (a b a' b' : ℝ × ℝ) :
    edge (a.1+t*b.1,a.2+t*b.2) (a'.1+t*b'.1,a'.2+t*b'.2) =
      edge a a' + t*mixedEdge a b a' b' + t^2*edge b b' := by
  unfold mixedEdge edge
  dsimp
  ring

/-- The mixed reading includes its return chord just as both wheels do. -/
theorem superposed_closed_area (t : ℝ) (a b : ℕ → ℝ × ℝ) (n : ℕ) :
    closedArea (fun k ↦ ((a k).1+t*(b k).1,(a k).2+t*(b k).2)) n =
      closedArea a n + t*((∑ k ∈ range n, mixedEdge (a k) (b k) (a (k+1)) (b (k+1))) +
        mixedEdge (a n) (b n) (a 0) (b 0)) + t^2*closedArea b n := by
  simp only [closedArea, superposed_edge, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem radial_edge (p : ℝ × ℝ) (c d : ℝ) :
    edge (c*p.1,c*p.2) (d*p.1,d*p.2) = 0 := by
  unfold edge
  dsimp
  ring

/-- A jump at log cutoff u has the common exp(-u/2) normalization.
Use unnormalized incoming coordinates x,y and jump a,b. -/
theorem normalized_jump (x y a b t : ℝ) :
    edge (t*x,t*y) (t*(x+a),t*(y+b)) = t^2*(x*b-y*a)/2 := by
  unfold edge
  dsimp
  ring

/-- A completely split prime has scalar mark -2 and zero oriented
cycle mark. Its area records the transverse coordinate already present. -/
theorem split_entry (x y w t : ℝ) :
    edge (t*x,t*y) (t*(x-2*w),t*y) = t^2*y*w := by
  unfold edge
  dsimp
  ring

/-- A later exit can be treated with the exact opposite increment,
but with the then-current transverse state. -/
theorem split_exit (x y w t : ℝ) :
    edge (t*x,t*y) (t*(x+2*w),t*y) = -(t^2*y*w) := by
  unfold edge
  dsimp
  ring

def lin (a b c d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a*p.1+b*p.2,c*p.1+d*p.2)

theorem edge_linear (a b c d : ℝ) (p q : ℝ × ℝ) :
    edge (lin a b c d p) (lin a b c d q) = (a*d-b*c)*edge p q := by
  unfold edge lin
  dsimp
  ring

theorem closedArea_linear (a b c d : ℝ) (z : ℕ → ℝ × ℝ) (n : ℕ) :
    closedArea (fun k => lin a b c d (z k)) n = (a*d-b*c)*closedArea z n := by
  simp only [closedArea,edge_linear,Finset.mul_sum,mul_add]

/-- Original phaseA and phaseB are the rows of this linear map. -/
theorem phase_AB_area (z : ℕ → ℝ × ℝ) (n : ℕ) :
    closedArea (fun k => lin (-1/2) (Real.sqrt 3/2)
      (-1/2) (-(Real.sqrt 3/2)) (z k)) n =
    (Real.sqrt 3/2)*closedArea z n := by
  rw [closedArea_linear]
  ring

theorem phase_BC_area (z : ℕ → ℝ × ℝ) (n : ℕ) :
    closedArea (fun k => lin (-1/2) (-(Real.sqrt 3/2)) 1 0 (z k)) n =
    (Real.sqrt 3/2)*closedArea z n := by
  rw [closedArea_linear]
  ring

theorem phase_CA_area (z : ℕ → ℝ × ℝ) (n : ℕ) :
    closedArea (fun k => lin 1 0 (-1/2) (Real.sqrt 3/2) (z k)) n =
    (Real.sqrt 3/2)*closedArea z n := by
  rw [closedArea_linear]
  ring

/-- The complementary cube-root commutator is (y,z) ↦ (z,-y).
The square-root commutator multiplies the same map by sqrt 2. -/
theorem cube_probe_area (z : ℕ → ℝ × ℝ) (n : ℕ) :
    closedArea (fun k => lin 0 1 (-1) 0 (z k)) n = closedArea z n := by
  rw [closedArea_linear]
  ring

theorem square_probe_area (z : ℕ → ℝ × ℝ) (n : ℕ) :
    closedArea (fun k => lin 0 (Real.sqrt 2) (-(Real.sqrt 2)) 0 (z k)) n =
      2*closedArea z n := by
  rw [closedArea_linear]
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination closedArea z n * h

theorem reflected_area (z : ℕ → ℝ × ℝ) (n : ℕ) :
    closedArea (fun k => lin 1 0 0 (-1) (z k)) n = -closedArea z n := by
  rw [closedArea_linear]
  ring

/-- A rail-versus-score graph instead measures the signed mass of a
single constant-active-set log cell. This uses the same integral
calculation as DyadicCellArea, with the original sign retained. -/
theorem signed_cell_integral (c l r : ℝ) :
    (∫ u in l..r, c*Real.exp (-(1/2:ℝ)*u)) =
      2*c*(Real.exp (-l/2)-Real.exp (-r/2)) := by
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : -(1/2:ℝ) ≠ 0),
      integral_exp, smul_eq_mul]
  rw [show -(1/2:ℝ)*r = -r/2 by ring,
      show -(1/2:ℝ)*l = -l/2 by ring]
  norm_num
  ring

end
end PrimeHorn.Planimeter

#print axioms PrimeHorn.Planimeter.radial_edge
#print axioms PrimeHorn.Planimeter.normalized_jump
#print axioms PrimeHorn.Planimeter.split_entry
#print axioms PrimeHorn.Planimeter.split_exit
#print axioms PrimeHorn.Planimeter.edge_linear
#print axioms PrimeHorn.Planimeter.closedArea_linear
#print axioms PrimeHorn.Planimeter.phase_AB_area
#print axioms PrimeHorn.Planimeter.phase_BC_area
#print axioms PrimeHorn.Planimeter.phase_CA_area
#print axioms PrimeHorn.Planimeter.cube_probe_area
#print axioms PrimeHorn.Planimeter.square_probe_area
#print axioms PrimeHorn.Planimeter.reflected_area
#print axioms PrimeHorn.Planimeter.signed_cell_integral
#print axioms PrimeHorn.Planimeter.superposed_edge
#print axioms PrimeHorn.Planimeter.superposed_closed_area
