import HelixFreePart

/-! Count the free positions after choosing a set of directions. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



def stepsUsed (S : Finset (Fin d)) : Finset (Fin (d+2)) :=
  insert 1 (S.image (fun i => i.succ.succ))

theorem step_ne_one (i : Fin d) : i.succ.succ ≠ 1 := by
  intro h
  have he := congrArg Fin.val h
  rw [Fin.val_succ,Fin.val_succ,Fin.val_one] at he
  omega

theorem steps_left (S : Finset (Fin d)) :
    (stepsUsed S)ᶜ.card = d+1-S.card := by
  have h : (1 : Fin (d+2)) ∉ S.image (fun i => i.succ.succ) := by
    rw [mem_image]
    rintro ⟨i,_,hi⟩
    exact step_ne_one i hi
  have hi : Function.Injective (fun i : Fin d => i.succ.succ) :=
    fun _ _ he => Fin.succ_injective _ (Fin.succ_injective _ he)
  rw [card_compl,Fintype.card_fin,stepsUsed,card_insert_of_notMem h,card_image_of_injective _ hi]
  omega

theorem steps_held (S : Finset (Fin d)) (v u : Fin (d+2) → ℕ) :
    (∀ i ∈ stepsUsed S, v i = u i) ↔
      v 1 = u 1 ∧ ∀ i ∈ S, Fin.tail (Fin.tail v) i = Fin.tail (Fin.tail u) i := by
  simp [stepsUsed,Fin.tail]

#print axioms steps_left
#print axioms steps_held
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
