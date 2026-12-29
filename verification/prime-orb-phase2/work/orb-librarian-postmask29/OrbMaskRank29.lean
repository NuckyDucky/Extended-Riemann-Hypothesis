import OrbPostMask29
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
namespace PrimeOrb.PostMask29
open PrimeOrb.Flags PrimeOrb.Fibres
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
attribute [local instance 2000] instDecidableEqFin
set_option maxHeartbeats 1200000

variable {w m : ℕ} {Q : Type}

/-- Rational extension of the coefficient operation for the fixed strips. -/
def project (d : Fin m → Label w) (x : Columns w m) :
    (Pair w → ℚ) →ₗ[ℚ] (Var w m → ℚ) where
  toFun f := Sum.elim (fun t => f (t.2,d t.1))
    (fun t => ∑ a, (x t.1 a : ℚ) * f (a,t.2))
  map_add' f g := by
    funext v
    rcases v with t|t
    · rfl
    · simp only [Sum.elim_inr,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c f := by
    funext v
    rcases v with t|t
    · rfl
    · simp only [Sum.elim_inr,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem project_row (d : Fin m → Label w) (x : Columns w m) (U : Q → Form w) (i : Q) :
    project d x (fun p => (whole U i p : ℚ)) = fun v => (rows d x U i v : ℚ) := by
  funext v
  rcases v with t|t
  · rfl
  · change (∑ a, (x t.1 a : ℚ) * (U i a t.2 : ℚ)) =
      ((∑ a, x t.1 a * U i a t.2 : ℤ) : ℚ)
    rw [Int.cast_sum]
    exact sum_congr rfl (fun _ _ => (Int.cast_mul _ _).symm)

/-- The comparison needs neither a height bound nor independence of the pivots. -/
theorem rank_le [Fintype Q] (d : Fin m → Label w) (x : Columns w m) (U : Q → Form w) :
    rank (rows d x U) ≤ rank (whole U) := by
  let f : Q → Pair w → ℚ := fun i p => whole U i p
  have eq : (fun i v => (rows d x U i v : ℚ)) = (project d x) ∘ f :=
    funext fun i => (project_row d x U i).symm
  unfold rank
  rw [eq,Set.range_comp,← Submodule.map_span]
  exact Submodule.finrank_map_le _ _

namespace Example

def pivot : Fin 1 → Label 1 := fun _ => ⟨0,by decide⟩
def column : Columns 1 1 := fun _ a => if a.val = 0 then 1 else 0
def hidden : Unit → Form 1 := fun _ a b => if a.val = 1 ∧ b.val = 1 then 1 else 0

theorem valid : Function.Injective pivot ∧ Frame (fun _ : Unit => (0 : Form 1))
    pivot column pivot 1 := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_,?_,?_,?_⟩
  · intro j a
    unfold column
    split <;> norm_num
  · intro j
    simp [column,pivot]
  · intro i j hij
    have he : i = j := Subsingleton.elim _ _
    subst j
    exact (lt_irrefl _ hij).elim
  · intro j p k
    simp

theorem strict_drop :
    rank (rows pivot column hidden) = 0 ∧ rank (whole hidden) = 1 := by
  have hz : (fun i v => (rows pivot column hidden i v : ℚ)) =
      fun _ : Unit => (0 : Var 1 1 → ℚ) := by
    funext i v
    rcases v with t|t
    · simp [rows,coeff,hidden,pivot]
    · have hs : (∑ a, column t.1 a * hidden i a t.2) = 0 := by
        apply sum_eq_zero
        intro a _
        by_cases ha : a.val = 0
        · simp [hidden,ha]
        · simp [column,ha]
      change ((∑ a, column t.1 a * hidden i a t.2 : ℤ) : ℚ) = 0
      rw [hs,Int.cast_zero]
  constructor
  · unfold rank
    rw [hz,Set.range_const]
    simp
  · let v : Pair 1 → ℚ := fun p => whole hidden () p
    have hv : v ≠ 0 := by
      intro he
      have hh := congrFun he (⟨1,by decide⟩,⟨1,by decide⟩)
      norm_num [v,whole,hidden] at hh
    change Module.finrank ℚ (Submodule.span ℚ (Set.range (fun _ : Unit => v))) = 1
    rw [Set.range_const]
    exact finrank_span_singleton hv

end Example

#print axioms project_row
#print axioms rank_le
#print axioms Example.valid
#print axioms Example.strict_drop
end PrimeOrb.PostMask29
end
