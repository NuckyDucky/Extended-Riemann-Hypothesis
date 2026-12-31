import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

namespace PrimeOrb.Projection31
noncomputable section
abbrev G := Equiv.Perm (Fin 3)
abbrev M := Matrix (Fin 3) (Fin 3) ℝ

def P (g : G) : M := Matrix.of fun i j => if g j = i then 1 else 0
def S₀ : M := !![1,0,0; 0,0,1; 0,1,0]
def S₁ : M := !![0,0,1; 0,1,0; 1,0,0]
def S₂ : M := !![0,1,0; 1,0,0; 0,0,1]
def fro (A : M) := ∑ i, ∑ j, (A i j)^2
def energy (A : M) := fro (A*S₀-S₀*A) + fro (A*S₁-S₁*A) + fro (A*S₂-S₂*A)
def weight (A : M) := energy A / 6 + (3-fro A)/2
def mix (u : ℝ) (A : M) : M := (1-u) • (1:M) + u • A

theorem energy_mix (A : M) (u : ℝ) : energy (mix u A) = u^2 * energy A := by
  have h (S : M) : mix u A * S - S * mix u A = u • (A*S-S*A) := by
    rw [mix,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      one_mul,mul_one,add_sub_add_left_eq_sub,smul_sub]
  have f (B : M) : fro (u • B) = u^2 * fro B := by
    simp only [fro,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  rw [energy,h,h,h,f,f,f,energy,mul_add,mul_add]

theorem trace_mix (A : M) (u : ℝ) :
    (mix u A).trace = 3-u*(3-A.trace) := by
  simp [mix,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one]
  ring

theorem norm_mix (A : M) (u : ℝ) :
    fro (mix u A) = 3*(1-u)^2 + 2*u*(1-u)*A.trace + u^2*fro A := by
  simp [fro,mix,Fin.sum_univ_succ,Matrix.trace,Matrix.diag_apply,Matrix.one_apply]
  ring

theorem extend (A : M) (h : weight A = 3-A.trace) (u : ℝ) :
    weight (mix u A) = 3-(mix u A).trace := by
  unfold weight at *
  rw [energy_mix,trace_mix,norm_mix]
  linear_combination u^2 * h

set_option maxHeartbeats 1200000 in
theorem cases3 : ∀ g : G,
    (g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 2) ∨
    (g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 1) ∨
    (g 0 = 2 ∧ g 1 = 1 ∧ g 2 = 0) ∨
    (g 0 = 1 ∧ g 1 = 0 ∧ g 2 = 2) ∨
    (g 0 = 1 ∧ g 1 = 2 ∧ g 2 = 0) ∨
    (g 0 = 2 ∧ g 1 = 0 ∧ g 2 = 1) := by decide +kernel

theorem sum3 (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + (f 1 + f 2) := by
  simp [Fin.sum_univ_succ]

set_option maxHeartbeats 1600000 in
theorem permutation (g : G) :
    energy (P g) = 6*(3-(P g).trace) ∧ fro (P g) = 3 := by
  rcases cases3 g with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    simp only [energy,fro,Matrix.sub_apply,Matrix.mul_apply,sum3,Matrix.trace,Matrix.diag_apply] <;>
    norm_num [S₀,S₁,S₂,P,a,b,c]

theorem segment (g : G) (u : ℝ) :
    weight (mix u (P g)) = 3-(mix u (P g)).trace := by
  apply extend
  rw [weight,(permutation g).1,(permutation g).2]
  ring

theorem square (g : G) : weight (P (g^2)) = 3-(P (g^2)).trace := by
  rw [weight,(permutation _).1,(permutation _).2]
  ring

def projector (h : G) := (1/2:ℝ) • ((1:M)+P h)

theorem collision (h : G) (hh : (P h).trace = 1) :
    energy (projector h) = 3 ∧ fro (projector h) = 2 ∧ (projector h).trace = 2 ∧
    weight (projector h) = 1 ∧ weight (projector h) = 3-(projector h).trace := by
  have he : projector h = mix (1/2) (P h) := by
    rw [projector,mix,smul_add,show (1:ℝ)-1/2=1/2 by norm_num]
  rw [he,segment,energy_mix,trace_mix,norm_mix,(permutation h).1,(permutation h).2,hh]
  norm_num

theorem swap_trace (h : G) (hs : h.IsSwap) : (P h).trace = 1 := by
  obtain ⟨x,y,hxy,rfl⟩ := hs
  simp only [Matrix.trace,Matrix.diag_apply,sum3]
  fin_cases x <;> fin_cases y <;> norm_num [P,Equiv.swap_apply_def] at *

theorem inertia (h : G) (hs : h.IsSwap) :
    energy (projector h) = 3 ∧ fro (projector h) = 2 ∧ (projector h).trace = 2 ∧
    weight (projector h) = 1 ∧ weight (projector h) = 3-(projector h).trace :=
  collision h (swap_trace h hs)

theorem defect (A : M) (u : ℝ) :
    weight (mix u A) - (3-(mix u A).trace) = u^2 * (weight A - (3-A.trace)) := by
  unfold weight
  rw [energy_mix,trace_mix,norm_mix]
  ring

theorem matrices : P (Equiv.swap 1 2) = S₀ ∧ P (Equiv.swap 0 2) = S₁ ∧
    P (Equiv.swap 0 1) = S₂ := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [P,Equiv.swap_apply_def,S₀,S₁,S₂]

theorem square_projector (h : G) (hs : h.IsSwap) :
    (projector h).transpose = projector h ∧ projector h * projector h = projector h := by
  have ha : (P h).transpose = P h := by
    ext i j
    obtain ⟨x,y,_,rfl⟩ := hs
    simp only [P,Matrix.transpose_apply,Matrix.of_apply]
    have he : (Equiv.swap x y) i = j ↔ (Equiv.swap x y) j = i :=
      Equiv.swap_apply_eq_iff.trans eq_comm
    by_cases e : (Equiv.swap x y) i = j
    · rw [ite_eq_left e,ite_eq_left (he.mp e)]
    · rw [ite_eq_right e,ite_eq_right (mt he.mpr e)]
  have hb : P h * P h = 1 := by
    ext i j
    obtain ⟨x,y,_,rfl⟩ := hs
    simp [Matrix.mul_apply,P,Matrix.one_apply,eq_comm]
  constructor
  · simp [projector,ha]
  · rw [projector,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,mul_add,hb,
      one_mul,one_mul,mul_one]
    module

def flat : M := Matrix.of fun _ _ => 1/3
theorem flat_values : energy flat = 0 ∧ fro flat = 1 ∧ flat.trace = 1 ∧
    weight flat ≠ 3-flat.trace := by
  simp only [weight,energy,fro,Matrix.sub_apply,Matrix.mul_apply,sum3,Matrix.trace,Matrix.diag_apply]
  norm_num [flat,S₀,S₁,S₂]
#print axioms energy_mix
#print axioms trace_mix
#print axioms norm_mix
#print axioms extend
#print axioms cases3
#print axioms sum3
#print axioms permutation
#print axioms segment
#print axioms square
#print axioms collision
#print axioms swap_trace
#print axioms inertia
#print axioms defect
#print axioms matrices
#print axioms square_projector
#print axioms flat_values
end
end PrimeOrb.Projection31
