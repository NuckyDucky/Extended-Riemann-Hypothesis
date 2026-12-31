import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace PrimeOrb.SignedPlane31
open Matrix
abbrev G := Equiv.Perm (Fin 3)
abbrev M := Matrix (Fin 2) (Fin 2) ℤ
abbrev Q := Matrix (Fin 2) (Fin 2) ℚ
def plane (x y : ℤ) := ![x,y,-x-y]
def basisRow := !![(1:ℤ),0; 0,1; -1,-1]
def row (i : Fin 2) : Fin 3 := i.castSucc
def B (g : G) : M := Matrix.of fun i j => -basisRow (g.symm (row i)) j
def fixed (g : G) : ℤ := ∑ i, if g i = i then (1:ℤ) else 0
def μ (g : G) := 1 - fixed g
def turn (g : G) := 3 - fixed (g^2)

theorem plane_iff (z : Fin 3 → ℤ) :
    (∑ i, z i) = 0 ↔ z = plane (z 0) (z 1) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change z 0 + (z 1 + z 2) = 0 ↔ _
  constructor
  · intro h
    funext i
    fin_cases i <;> simp [plane]
    omega
  · intro h
    have hh := congrFun h 2
    simp [plane] at hh
    omega

theorem coefficients (i : Fin 3) (x y : ℤ) :
    basisRow i 0*x + basisRow i 1*y = plane x y i := by
  fin_cases i <;> simp [basisRow,plane]
  ring

theorem coordinates (g : G) (x y : ℤ) (i : Fin 2) :
    (B g *ᵥ ![x,y]) i = -plane x y (g.symm (row i)) := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,← coefficients]
  simp [B]
  ring

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem group_rule : ∀ g h : G, B (g*h) = -(B g * B h) := by decide +kernel
theorem joint : ∀ g : G, μ g = (B g).trace ∧ turn g = 2-((B g)^2).trace := by
  decide +kernel

theorem identity : B 1 = -1 := by decide +kernel

def J : M := !![1,1;-1,0]
theorem cycle : ∀ g : G, fixed g = 0 →
    (B g = J ∨ B g = 1-J) ∧ B g ^ 2 - B g + 1 = 0 ∧ B g ^ 3 = -1 ∧
    μ g = 1 ∧ turn g = 3 := by decide +kernel

theorem swap_table : ∀ x y : Fin 3, x ≠ y →
    let g := Equiv.swap x y
    (B g)^2 = 1 ∧ (B g).trace = 0 ∧ μ g = 0 ∧ turn g = 0 := by decide +kernel

theorem reflection (h : G) (hs : h.IsSwap) :
    (B h)^2 = 1 ∧ (B h).det = -1 ∧ μ h = 0 ∧ turn h = 0 := by
  obtain ⟨x,y,hxy,rfl⟩ := hs
  have hh := swap_table x y hxy
  refine ⟨hh.1,?_,hh.2.2⟩
  rw [Matrix.det_fin_two]
  clear hh
  revert hxy
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem J_cube : J^2 - J + 1 = 0 ∧ J^3 = -1 ∧ J^6 = 1 := by decide +kernel

def signedInertia (h : G) : Q :=
  (1/2:ℚ) • ((B h).map (fun z : ℤ => (z:ℚ)) - (1:Q))

theorem inertia_table : ∀ x y : Fin 3, x ≠ y →
    let A := signedInertia (Equiv.swap x y)
    A^2 = -A ∧ A.trace = -1 ∧ 2-(A^2).trace = 1 := by decide +kernel

theorem inertia (h : G) (hs : h.IsSwap) :
    let A := signedInertia h
    A^2 = -A ∧ A.trace = -1 ∧ 2-(A^2).trace = 1 := by
  obtain ⟨x,y,hxy,rfl⟩ := hs
  exact inertia_table x y hxy

def col (i : Fin 3) : Matrix (Fin 2) (Fin 1) ℚ :=
  ![!![-1; (1/2:ℚ)], !![(1/2:ℚ); -1], !![(1:ℚ); 1]] i

def cov (i : Fin 3) : Matrix (Fin 1) (Fin 2) ℚ :=
  ![!![(1:ℚ),0], !![(0:ℚ),1], !![(-1/2:ℚ),-1/2]] i

theorem factor : ∀ x y : Fin 3, x ≠ y → ∃ i : Fin 3,
    signedInertia (Equiv.swap x y) = col i * cov i ∧ (-cov i) * col i = 1 := by
  decide +kernel

theorem rank_one_inertia (h : G) (hs : h.IsSwap) : (signedInertia h).rank = 1 := by
  obtain ⟨x,y,hxy,rfl⟩ := hs
  obtain ⟨i,hi,he⟩ := factor x y hxy
  rw [hi]
  have hu := (rank_mul_le_left (col i) (cov i)).trans (rank_le_width (col i))
  have eq : (-cov i) * (col i * cov i) * (-col i) = 1 := by
    rw [← Matrix.mul_assoc,he,Matrix.one_mul,Matrix.mul_neg]
    rw [Matrix.neg_mul] at he
    exact he
  have hl := (rank_mul_le_left ((-cov i) * (col i * cov i)) (-col i)).trans
    (rank_mul_le_right (-cov i) (col i * cov i))
  rw [eq,Matrix.rank_one,Fintype.card_fin] at hl
  exact le_antisymm hu hl

theorem action (g : G) (x y : ℤ) :
    plane ((B g *ᵥ ![x,y]) 0) ((B g *ᵥ ![x,y]) 1) =
      fun i => -plane x y (g.symm i) := by
  let z : Fin 3 → ℤ := fun i => -plane x y (g.symm i)
  have h : ∑ i, z i = 0 := by
    unfold z
    rw [Finset.sum_neg_distrib,Equiv.sum_comp]
    simp [plane,Fin.sum_univ_succ]
  rw [coordinates,coordinates]
  exact ((plane_iff z).mp h).symm

theorem distinct (h : G) (hs : h.IsSwap) (g : G) :
    signedInertia h ≠ (B g).map (fun z : ℤ => (z:ℚ)) := by
  obtain ⟨x,y,hxy,rfl⟩ := hs
  exact (show ∀ x y : Fin 3, x ≠ y → ∀ g : G,
    signedInertia (Equiv.swap x y) ≠ (B g).map (fun z : ℤ => (z:ℚ)) by decide +kernel) x y hxy g

theorem inertia_projection (h : G) (hs : h.IsSwap) :
    (-signedInertia h)^2 = -signedInertia h ∧ (-signedInertia h).rank = 1 := by
  have hle (A : Q) : (-A).rank ≤ A.rank := by
    simpa using rank_mul_le_right (-1:Q) A
  have he : (-signedInertia h).rank = (signedInertia h).rank :=
    le_antisymm (hle _) (by simpa using hle (-signedInertia h))
  exact ⟨(neg_sq _).trans (inertia h hs).1,he.trans (rank_one_inertia h hs)⟩

theorem table : ∀ g : G, (μ g = -2 ∧ turn g = 0) ∨
    (μ g = 0 ∧ turn g = 0) ∨ (μ g = 1 ∧ turn g = 3) := by decide +kernel
#print axioms plane_iff
#print axioms coefficients
#print axioms coordinates
#print axioms group_rule
#print axioms joint
#print axioms identity
#print axioms cycle
#print axioms swap_table
#print axioms reflection
#print axioms J_cube
#print axioms inertia_table
#print axioms inertia
#print axioms factor
#print axioms rank_one_inertia
#print axioms action
#print axioms distinct
#print axioms inertia_projection
#print axioms table
end PrimeOrb.SignedPlane31
