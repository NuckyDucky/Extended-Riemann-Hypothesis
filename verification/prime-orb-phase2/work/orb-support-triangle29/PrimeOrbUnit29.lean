import PrimeOrbLinear29

/-!
# The two-dimensional exception to the triangular cut

The crossed identity on two labels is the sum of the swap and the
outer square of the alternating two-form. Both columns are legal.
-/
noncomputable section
namespace PrimeOrb.Triangle.Unit
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
set_option maxHeartbeats 1400000

def alt (a b : Label 1) : ℤ := (b.val : ℤ) - a.val
def eqv (a b : Label 1) : ℤ := if a = b then 1 else 0

def wedge : Term 1 :=
  ⟨1,0,by decide,(fun a i _ => eqv a i),(fun b i _ => alt i b),
    (fun c j _ => eqv c j),(fun d j _ => alt j d),0⟩

def swap : Term 1 :=
  ⟨0,1,by decide,(fun a _ i => eqv a i),(fun b _ i => eqv b i),
    (fun c _ j => eqv c j),(fun d _ j => eqv d j),0⟩

def family (j : Fin 2) : Term 1 := if j = 0 then wedge else swap

theorem binary (j : Fin 2) : Binary (family j) := by
  have ha (a b : Label 1) : |alt a b| ≤ 1 := by
    unfold alt
    have hx := a.isLt
    have hy := b.isLt
    norm_num at hx hy
    rw [abs_le]
    omega
  have he (a b : Label 1) : |eqv a b| ≤ 1 := by unfold eqv; split <;> simp
  unfold family
  split
  · exact ⟨fun _ _ _ => he _ _,fun _ _ _ => ha _ _,fun _ _ _ => he _ _,fun _ _ _ => ha _ _⟩
  · exact ⟨fun _ _ _ => he _ _,fun _ _ _ => he _ _,fun _ _ _ => he _ _,fun _ _ _ => he _ _⟩

theorem identity (x : Quad 1) : target x = read (family 0) x + read (family 1) x := by
  obtain ⟨⟨a,b⟩,c,d⟩ := x
  rw [show family 0 = wedge by simp [family], show family 1 = swap by simp [family]]
  change (if a = c ∧ b = d then (1:ℤ) else 0) =
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ _s : Fin 1, ∑ _t : Fin 1,
      eqv a i * alt i b * eqv c j * alt j d) +
    ∑ _i : Fin 1, ∑ _j : Fin 1, ∑ s : Fin 2, ∑ t : Fin 2,
      eqv a t * eqv b s * eqv c s * eqv d t
  simp only [Fin.sum_univ_one, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [eqv,alt]

theorem fails (C : ℕ) : ¬ Separates C family := by
  rintro ⟨f,_,kill,ne⟩
  apply ne
  simp_rw [identity,mul_add,sum_add_distrib,kill,add_zero]

theorem witness : ∃ t : Fin 2 → Term 1, (∀ j, Binary (t j)) ∧ ∀ C, ¬ Separates C t :=
  ⟨family,binary,fails⟩

end PrimeOrb.Triangle.Unit
end
#print axioms PrimeOrb.Triangle.Unit.identity
#print axioms PrimeOrb.Triangle.Unit.witness
