import CylinderCore
import CylinderProfile

/-!
# A product that passes every single-letter test

Keep the second and fourth letters perfectly, and forget the other
two. A single ordered contrast separates the result. Even adding one
permutation mask of every width does not repair the missing distinction.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {k : ℕ}

def halves (k : ℕ) : Label (2*k) ≃ Label k × Label k :=
  Fintype.equivOfCardEq (by simp [Label,two_mul,pow_add])

def blind (k : ℕ) : Term (2*k) :=
  ⟨k,k,by omega,
   (fun _ i y => if i = y then 1 else 0),
   (fun b i x => if (halves k b).1 = i then if (halves k b).2 = x then 1 else 0 else 0),
   (fun _ j x => if j = x then 1 else 0),
   (fun d j y => if halves k d = (y,j) then 1 else 0),0⟩

theorem blind_binary (k : ℕ) : Binary (blind k) := by
  unfold Binary blind
  refine ⟨?_,?_,?_,?_⟩ <;> intro a i y <;> dsimp <;> split_ifs <;> norm_num

theorem blind_eq (a b c d : Label (2*k)) :
    (blind k).contract a b c d = if b = d then 1 else 0 := by
  simp only [Term.contract,blind]
  rw [sum_eq_single (halves k b).1]
  · rw [sum_eq_single (halves k b).2]
    · rw [sum_eq_single (halves k b).2]
      · rw [sum_eq_single (halves k b).1]
        · simp [eq_comm]
        · intro y _ n
          simp [Ne.symm n]
        · exact fun no => False.elim (no (mem_univ _))
      · intro x _ n
        simp [Ne.symm n]
      · exact fun no => False.elim (no (mem_univ _))
    · intro j _ n
      refine sum_eq_zero fun x _ => ?_
      by_cases e : j = x
      · subst x
        simp [Ne.symm n]
      · simp [e]
    · exact fun no => False.elim (no (mem_univ _))
  · intro i _ n
    simp [Ne.symm n]
  · exact fun no => False.elim (no (mem_univ _))

theorem blind_matches (a b d : Label (2*k)) :
    (blind k).contract a b a d = target ((a,b),(a,d)) := by
  simp [blind_eq,target]

theorem blind_contrast {a c : Label (2*k)} (h : a ≠ c) (b : Label (2*k)) :
    (blind k).contract a b a b - (blind k).contract c b a b = 0 ∧
    target ((a,b),(a,b)) - target ((c,b),(a,b)) = 1 := by
  simp [blind_eq,target,h.symm]

/-- One extra summand beside every width of adjacent permutation masks. -/
def augmented (k : ℕ) : Fin (2*k+2) → Term (2*k) :=
  Fin.cons (blind k) exampleTerm

theorem augmented_binary (k : ℕ) (j : Fin (2*k+2)) : Binary (augmented k j) := by
  cases j using Fin.cases with
  | zero => simpa [augmented] using blind_binary k
  | succ j => simpa [augmented] using example_binary j

theorem augmented_full (hk : 0 < k) : Full (augmented k) := by
  intro s hs
  rw [Fin.sum_univ_succ]
  have h := example_full (w := 2*k) (by omega) s hs
  simp only [augmented,Fin.cons_succ]
  exact lt_of_lt_of_le h (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _))


theorem repeated_miss {w : ℕ} (j : Fin (w+1)) {a b : Label w}
    (h : a ≠ b) (c : Label w) : (exampleTerm j).contract c b a b = 0 := by
  simp only [Term.contract,exampleTerm,mask]
  refine sum_eq_zero fun i _ => sum_eq_zero fun m _ => sum_eq_zero fun x _ =>
    sum_eq_zero fun y _ => ?_
  split_ifs with hc hb ha hd
  · apply False.elim
    apply h
    apply (digits j).injective
    have eq : x = y := congrArg Prod.snd (hb.symm.trans hd)
    rw [ha,hd,eq]
  all_goals norm_num

theorem augmented_equal {a b : Label (2*k)} (h : a ≠ b) (j : Fin (2*k+2)) :
    (augmented k j).contract a b a b = (augmented k j).contract b b a b := by
  cases j using Fin.cases with
  | zero => simp [augmented,blind_eq]
  | succ j => simp [augmented,repeated_miss j h]

theorem augmented_separates (hk : 0 < k) : Separates 0 (augmented k) := by
  let a : Label (2*k) := 0
  let b : Label (2*k) := ⟨1, one_lt_pow₀ (by decide) (by omega)⟩
  have h : a ≠ b := by intro he; have := congrArg Fin.val he; simp [a,b] at this
  let P : Quad (2*k) := ((a,b),(a,b))
  let Q : Quad (2*k) := ((b,b),(a,b))
  let f (x : Quad (2*k)) : ℤ := (if x = P then 1 else 0) - (if x = Q then 1 else 0)
  have evalF (Y : Quad (2*k) → ℤ) : ∑ x, f x * Y x = Y P - Y Q := by
    simp [f,sub_mul,ite_mul,sum_sub_distrib]
  refine ⟨f,fun x => ?_,fun j => ?_,?_⟩
  · unfold f
    split_ifs <;> norm_num
  · rw [evalF,sub_eq_zero]
    exact augmented_equal h j
  · rw [evalF]
    simp [P,Q,target,h.symm]

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.blind_eq
#print axioms FieldTarget.CylinderTest.blind_matches
#print axioms FieldTarget.CylinderTest.blind_contrast
#print axioms FieldTarget.CylinderTest.augmented_binary
#print axioms FieldTarget.CylinderTest.augmented_full
#print axioms FieldTarget.CylinderTest.repeated_miss
#print axioms FieldTarget.CylinderTest.augmented_equal
#print axioms FieldTarget.CylinderTest.augmented_separates
