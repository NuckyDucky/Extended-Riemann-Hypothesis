import CylinderScale

/-!
# A control for the width bounds

Let every input be a pair of complementary digits. Match adjacent
digits using ordinary equality masks. All four tables are nonzero.
One table of each shape passes every width inequality. A single
crossed input nevertheless vanishes on every table in the list.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w : ℕ}

def digits (j : Fin (w+1)) : Label w ≃ Label (w-j.val) × Label j.val :=
  Fintype.equivOfCardEq (by
    simp only [Label,Fintype.card_fin,Fintype.card_prod,← pow_add,Nat.sub_add_cancel (by omega : j.val ≤ w)])

def mask (j : Fin (w+1)) : Table w (w-j.val) j.val :=
  fun a i b => if digits j a = (i,b) then 1 else 0

def exampleTerm (j : Fin (w+1)) : Term w :=
  ⟨w-j.val,j.val,by omega,mask j,mask j,mask j,mask j,0⟩

theorem example_binary (j : Fin (w+1)) : Binary (exampleTerm j) := by
  have h : ∀ x i b, |mask j x i b| ≤ 1 := by
    intro x i b
    unfold mask
    split <;> norm_num
  exact ⟨h,h,h,h⟩

theorem example_nonzero (j : Fin (w+1)) (x : Label w) :
    mask j x (digits j x).1 (digits j x).2 = 1 := by simp [mask]

theorem example_full (hw : 0 < w) : Full (exampleTerm (w := w)) := by
  intro s hs
  let j : Fin (w+1) := ⟨s/2,by omega⟩
  let l : Fin (w+1) := if j.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have ne : l ≠ j := by
    intro eq
    have e := congrArg Fin.val eq
    unfold l at e
    split at e
    · change 1 = j.val at e
      omega
    · change 0 = j.val at e
      omega
  have h : 2^(2*w) ≤ 2 * load (exampleTerm j) s := by
    simp only [load,exampleTerm,j,mul_min_of_nonneg _ _ (by decide : (0:ℕ) ≤ 2)]
    apply le_min
    · rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
  apply h.trans_lt
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  rw [← add_sum_erase _ _ (mem_univ j)]
  apply Nat.lt_add_of_pos_right
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨l,mem_erase.mpr ⟨ne,mem_univ l⟩,by unfold load; positivity⟩

theorem example_miss (j : Fin (w+1)) {a b : Label w} (h : a ≠ b) :
    (exampleTerm j).contract a b a b = 0 := by
  simp only [Term.contract,exampleTerm,mask]
  refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => sum_eq_zero fun x _ =>
    sum_eq_zero fun y _ => ?_
  split_ifs with ha hb hc hd
  · apply False.elim
    apply h
    apply (digits j).injective
    have eq : i = k := congrArg Prod.fst (ha.symm.trans hc)
    rw [ha,hd,eq]
  all_goals norm_num

theorem example_separates (hw : 0 < w) :
    Separates 0 (exampleTerm (w := w)) := by
  let a : Label w := ⟨0,by positivity⟩
  let b : Label w := ⟨1,one_lt_pow₀ (by decide) hw.ne'⟩
  have h : a ≠ b := by intro eq; have := congrArg Fin.val eq; simp [a,b] at this
  let p : Quad w := ((a,b),(a,b))
  refine ⟨fun x => if x = p then 1 else 0,fun x => ?_,fun j => ?_,?_⟩
  · dsimp only
    split <;> norm_num
  · simpa [ite_mul,read,p] using example_miss j h
  · simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    simp [target,p]

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.example_binary
#print axioms FieldTarget.CylinderTest.example_nonzero
#print axioms FieldTarget.CylinderTest.example_full
#print axioms FieldTarget.CylinderTest.example_miss
#print axioms FieldTarget.CylinderTest.example_separates
