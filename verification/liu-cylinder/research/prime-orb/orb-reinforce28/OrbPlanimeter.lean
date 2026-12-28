import CylinderPlanimeter

/-! The real reflection matrices realize the oriented edge exactly.
Helminen, 2612.10132v1, Proposition 6.3 specializes to unit inputs.
Nothing here assumes the synthetic triangle identification. -/
noncomputable section
namespace PrimeOrb.Orientation
open PrimeHorn.Planimeter Matrix Finset
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 900000

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def U (p : ℝ × ℝ) : M := !![p.1,p.2;p.2,-p.1]
def radiusSq (p : ℝ × ℝ) := p.1^2 + p.2^2
def skew (p q : ℝ × ℝ) : M := U p * U q - U q * U p
def cycle (p q : ℝ × ℝ) := 2 * Matrix.trace (U p * U q * ((U p)ᵀ * (U q)ᵀ))

theorem orthogonal (p : ℝ × ℝ) : (U p)ᵀ * U p = radiusSq p • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U,Matrix.mul_apply,Fin.sum_univ_two,radiusSq] <;> ring

theorem entries (p q : ℝ × ℝ) :
    skew p q = !![0,4 * edge p q;-(4 * edge p q),0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew,U,edge] <;> ring

theorem oriented (p q : ℝ × ℝ) : skew p q 0 1 = 4 * edge p q := by
  rw [entries]
  rfl

theorem frobenius (p q : ℝ × ℝ) : ‖skew p q‖^2 = 32 * edge p q ^ 2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity),entries]
  simp [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  ring

theorem defect (p q : ℝ × ℝ) :
    4 * radiusSq p * radiusSq q - cycle p q = ‖skew p q‖^2 := by
  rw [frobenius,cycle,Matrix.trace_fin_two]
  simp [radiusSq,U,edge,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem unit_defect (p q : ℝ × ℝ) (hp : radiusSq p = 1) (hq : radiusSq q = 1) :
    4 - cycle p q = 32 * edge p q ^ 2 := by
  simpa only [hp,hq,mul_one] using (defect p q).trans (frobenius p q)

theorem cube (p q : ℝ × ℝ) :
    skew (lin 0 1 (-1) 0 p) (lin 0 1 (-1) 0 q) = skew p q := by
  rw [entries,entries,edge_linear]
  norm_num

theorem reverse (p q : ℝ × ℝ) :
    skew q p = -skew p q ∧ cycle q p = cycle p q := by
  have h : skew q p = -skew p q := (neg_sub (U p * U q) (U q * U p)).symm
  have k := defect q p
  rw [h,norm_neg] at k
  refine ⟨h,?_⟩
  linear_combination defect p q - k

/-- Two orthogonal unit inputs with identical unsigned defect after reversal. -/
theorem witness :
    cycle (1,0) (0,1) = -4 ∧ cycle (0,1) (1,0) = -4 ∧
      edge (1,0) (0,1) = 1/2 ∧ edge (0,1) (1,0) = -1/2 := by
  have h := unit_defect (1,0) (0,1) (by norm_num [radiusSq]) (by norm_num [radiusSq])
  rw [(reverse (1,0) (0,1)).2]
  norm_num [edge] at h ⊢
  linarith

def chordSum (z : ℕ → ℝ × ℝ) (n : ℕ) :=
  (∑ i ∈ range n, skew (z i) (z (i+1)) 0 1) + skew (z n) (z 0) 0 1

theorem closed (z : ℕ → ℝ × ℝ) (n : ℕ) :
    chordSum z n = 4 * closedArea z n := by
  simp only [chordSum,closedArea,oriented,← Finset.mul_sum,mul_add]

theorem cube_closed (z : ℕ → ℝ × ℝ) (n : ℕ) :
    chordSum (fun i => lin 0 1 (-1) 0 (z i)) n = chordSum z n := by
  rw [closed,closed,cube_probe_area]

#print axioms orthogonal
#print axioms oriented
#print axioms frobenius
#print axioms defect
#print axioms unit_defect
#print axioms reverse
#print axioms witness
#print axioms closed
#print axioms cube_closed
end PrimeOrb.Orientation
