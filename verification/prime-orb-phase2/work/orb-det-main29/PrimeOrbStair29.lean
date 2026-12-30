import PrimeOrbPencilArea29

/-!
# A crossed contraction with a descending output

On input (i+1,j) read output (j,i). Its sum of label indices drops by one.
Earlier rows may contribute. A row of higher or equal weight cannot
interfere, except for the selected row. The identity has strictly lower
weight, so every direction with nonzero contraction coefficient survives.
-/
noncomputable section
namespace PrimeOrb.Pencil
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle PrimeOrb.Rectangle PrimeOrb.ResponseArea
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
variable {w r k : ℕ}


theorem triangular_rank {I J : Type} [Fintype I] [Fintype J] (M : Matrix I I ℚ)
    (u v : J → I) (h : J → ℕ) (diag : ∀ x, M (u x) (v x) ≠ 0)
    (early : ∀ x y, x ≠ y → h y ≤ h x → M (u x) (v y) = 0) :
    Fintype.card J ≤ M.rank := by
  have indep : LinearIndependent ℚ (M.submatrix u v).row := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c rel x
    by_contra hx
    let s := univ.filter (fun x => c x ≠ 0)
    have ns : s.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    obtain ⟨y,hy,least⟩ := exists_min_image s h ns
    have cy := (mem_filter.mp hy).2
    have eq := congrFun rel y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq
    change (∑ i, c i * M (u i) (v y)) = 0 at eq
    rw [sum_eq_single_of_mem y (mem_univ _)] at eq
    · exact mul_ne_zero cy (diag y) eq
    · intro i _ hi
      by_cases z : c i = 0
      · rw [z,zero_mul]
      · rw [early i y hi (least i (mem_filter.mpr ⟨mem_univ _,z⟩)),mul_zero]
  exact indep.rank_matrix.symm.le.trans (Matrix.rank_submatrix_le _ _ _)

def Stair (z : Term w) : Prop :=
  (∀ a b c d : Label w, a.val = d.val+1 → b = c → read z ((a,b),(c,d)) ≠ 0) ∧
  (∀ a b c d : Label w, read z ((a,b),(c,d)) ≠ 0 → a.val ≤ d.val+1 ∧ b.val ≤ c.val)

abbrev Strip (w : ℕ) := Fin (2^w-1) × Label w

def input (x : Strip w) : Pair w := (⟨x.1.val+1,by have := x.1.isLt; omega⟩,x.2)
def output (x : Strip w) : Pair w := (x.2,⟨x.1.val,by have := x.1.isLt; omega⟩)

theorem stair_rank {z : Term w} (hz : Stair z) (a b : ℤ) (ha : a ≠ 0) :
    (2^w-1)*2^w ≤ (pencil z (id : Label w → Label w) a b).rank := by
  have card : Fintype.card (Strip w) = (2^w-1)*2^w := by simp [Strip,Label]
  rw [← card]
  apply triangular_rank _ input output (fun x => x.1.val + x.2.val)
  · intro x
    have edge := hz.1 (input x).1 (input x).2 (output x).1 (output x).2 rfl rfl
    have zero : target (input x,output x) = 0 := by
      rw [target,ite_eq_right]
      rintro ⟨h,g⟩
      have e := congrArg Fin.val h
      have f := congrArg Fin.val g
      simp only [input,output] at e f
      omega
    change (((a * read z (input x, output x) + b * target (input x,output x)) : ℤ) : ℚ) ≠ 0
    rw [zero,mul_zero,add_zero]
    exact_mod_cast mul_ne_zero ha edge
  · intro x y ne le
    have zero : target (input x,output y) = 0 := by
      rw [target,ite_eq_right]
      rintro ⟨h,g⟩
      have e := congrArg Fin.val h
      have f := congrArg Fin.val g
      simp only [input,output] at e f
      omega
    have empty : read z (input x, output y) = 0 := by
      by_contra h
      have q := hz.2 _ _ _ _ h
      change x.1.val + 1 ≤ y.1.val + 1 ∧ x.2.val ≤ y.2.val at q
      exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    change (((a * read z (input x, output y) + b * target (input x,output y)) : ℤ) : ℚ) = 0
    rw [zero,empty,mul_zero,mul_zero,add_zero,Int.cast_zero]

theorem identity_rank (z : Term w) :
    (pencil z (id : Label w → Label w) 0 1).rank = 2^w*2^w := by
  have h : pencil z (id : Label w → Label w) 0 1 = 1 := by
    ext x y
    simp [pencil,target,includeRow,Matrix.one_apply,Prod.ext_iff]
  rw [h,Matrix.rank_one]
  simp [Rect,Label]

def expense (t : Fin (r+1) → Term w) (p : Fin (r+1)) : ℕ :=
  ∑ i : Fin r, 4^(t (p.succAbove i)).v

theorem afford (hw : 0 < w) (t : Fin (r+1) → Term w) (p : Fin (r+1))
    (pay : 17*expense t p ≤ 14*((2^w-1)*2^w)) (a b : ℤ)
    (hr : (2^w-1)*2^w ≤ (pencil (t p) (id : Label w → Label w) a b).rank) :
    Available t p a b := by
  have ge : 2 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  refine ⟨w,id,Function.injective_id,lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hr,?_⟩
  have sumle : (∑ i : Fin r, rows (t (p.succAbove i)) w) ≤ expense t p := by
    refine sum_le_sum fun i _ => ?_
    unfold rows
    rw [pow_mul]
    exact min_le_left _ _
  unfold bill
  rw [show 14*w+(2*w+w)=17*w by omega,mul_comm 17 w,mul_assoc,mul_comm 14 w,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 17 sumle).trans
    (pay.trans (Nat.mul_le_mul_left _ hr)))

/-- No assumption on the entries of the other binary columns. -/
theorem stair (hw : 0 < w) (t : Fin (r+1) → Term w) (ht : ∀ i, Binary (t i))
    (p : Fin (r+1)) (hz : Stair (t p)) (pay : 17*expense t p ≤ 14*((2^w-1)*2^w)) :
    Turn t p ∧ Separates 33 t := by
  have start := afford hw t p pay 0 1 (by
    rw [identity_rank]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h := turn hw t ht p start (fun a b ha => afford hw t p pay a b (stair_rank hz a b ha))
  exact ⟨h,separate33 hw t p h⟩


/-- An actual full-width binary pivot with many allowed entries above
the leading edge. Its contraction factors as [a ≤ d+1] [b ≤ c]. -/
def exampleTerm (w : ℕ) : Term w :=
  ⟨0,w,by omega,(fun a _ i => if a.val ≤ i.val+1 then 1 else 0),
    (fun b _ i => if b.val ≤ i.val then 1 else 0),
    (fun c _ i => if i = c then 1 else 0),
    (fun d _ i => if i = d then 1 else 0),0⟩

theorem legal (w : ℕ) : Binary (exampleTerm w) := by
  unfold Binary
  refine ⟨?_,?_,?_,?_⟩ <;> intro a i j <;> simp only [exampleTerm] <;> split <;> simp

theorem evaluate (a b c d : Label w) : read (exampleTerm w) ((a,b),(c,d)) =
    (if a.val ≤ d.val+1 then 1 else 0) * (if b.val ≤ c.val then 1 else 0) := by
  change (∑ _i : Fin 1, ∑ _j : Fin 1, ∑ s : Label w, ∑ q : Label w,
    (if a.val ≤ q.val+1 then (1:ℤ) else 0) * (if b.val ≤ s.val then 1 else 0) *
    (if s = c then 1 else 0) * (if q = d then 1 else 0)) = _
  simp only [Fin.sum_univ_one,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem example_stair (w : ℕ) : Stair (exampleTerm w) := by
  constructor
  · intro a b c d ha hb
    rw [evaluate,hb,ha]
    simp
  · intro a b c d
    rw [evaluate]
    split_ifs <;> simp_all

/-- The other four columns may take any legal binary values. -/
theorem three (t : Fin 5 → Term 3) (ht : ∀ i, Binary (t i))
    (hz : t 0 = exampleTerm 3)
    (widths : ∀ i : Fin 4, (t i.succ).v = ![0,1,2,2] i) :
    Turn t 0 ∧ Separates 33 t := by
  refine stair (by decide) t ht 0 (hz.symm ▸ example_stair _) ?_
  simp only [expense,Fin.succAbove_zero,widths,Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide

/-- The other five columns may take any legal binary values. -/
theorem four (t : Fin 6 → Term 4) (ht : ∀ i, Binary (t i))
    (hz : t 0 = exampleTerm 4)
    (widths : ∀ i : Fin 5, (t i.succ).v = ![0,1,1,3,3] i) :
    Turn t 0 ∧ Separates 33 t := by
  refine stair (by decide) t ht 0 (hz.symm ▸ example_stair _) ?_
  simp only [expense,Fin.succAbove_zero,widths,Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide

end PrimeOrb.Pencil
end
#print axioms PrimeOrb.Pencil.stair_rank
#print axioms PrimeOrb.Pencil.stair
#print axioms PrimeOrb.Pencil.legal
#print axioms PrimeOrb.Pencil.evaluate
#print axioms PrimeOrb.Pencil.three
#print axioms PrimeOrb.Pencil.four
