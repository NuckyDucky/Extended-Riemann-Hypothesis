import SingleFlags
import OrbThird

/-! ## The stored signs across all words, with the tail sent only once

Uses Prime Orb counts in OrbReturns and the cyclic observations in OrbLastMask.
-/
noncomputable section
namespace OrbArithmetic.Single
open OrbDelay OrbDelay.Cyclic OrbDelay.SignCount ThreeLetters OrbCounts
open OrbArithmetic.Signed OrbArithmetic.Cylinders
open DelayedWords CompleteLevels
open scoped Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
set_option linter.concreteInstances false
variable {d b n : ℕ}
variable (P : Type) [Field P]

abbrev Answers (d b n : ℕ) := Fin n → Slots d b → Ix d → Bool

def keep (e : Packing d b) (t : Picks d b n) (x : Words b n)
    (i : Fin n) (j : Slots d b) := subtotal ((retain P e t x i).1 j)

def rows (e : Packing d b) (x : Words b n) : Answers d b n :=
  fun i j => flags ((e (x i)).1 j)

def fill (e : Packing d b) (c : Answers d b n) : Words b n :=
  fun i => e.symm (fun j => tie (c i j), ⟨0,by positivity⟩)

theorem restore (e : Packing d b) (c : Answers d b n) : rows e (fill e c) = c := by
  funext i j
  simp [rows,fill,flags_tie]

theorem size (d b n : ℕ) : Nat.card (Answers d b n) = 2^(missed d b*n) := by
  simp only [Answers,Slots,missed,Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,← pow_mul]
  simp [Ix]

variable [IsAlgClosed P] [CharP P 277]

theorem keep_iff (e : Packing d b) (t u : Picks d b n) {x y : Words b n} :
    keep P e t x = keep P e u y ↔ rows e x = rows e y := by
  rw [funext_iff,funext_iff (f:=rows e x) (g:=rows e y)]
  refine forall_congr' fun i => ?_
  rw [funext_iff,funext_iff (f:=rows e x i) (g:=rows e y i)]
  exact forall_congr' fun j =>
    subtotal_iff P (x:=(e (x i)).1 j) (y:=(e (y i)).1 j) (t x i j) (u y i j)

theorem count_keep (e : Packing d b) (t : Picks d b n) :
    Nat.card (Set.range (keep P e t)) = 2^(missed d b*n) := by
  have onto : Function.Surjective (rows (n:=n) e) := fun c => ⟨_,restore e c⟩
  rw [Channel.count_by _ _ onto (fun x y => keep_iff P e t t),size]

theorem combine (e : Packing d b) (t u : Picks d b n) {x y : Words b n}
    (h : Single.first P e t x = Single.first P e u y)
    (k : keep P e t x = keep P e u y) : x = y := by
  funext i
  apply e.injective
  have tail := congrArg Prod.snd (congrFun h i)
  refine Prod.ext (funext fun j => ?_) tail
  exact recover P (s:=t x i j) (t:=u y i j)
    (congrFun (congrArg Prod.fst (congrFun h i)) j) (congrFun (congrFun k i) j)

theorem same_first (e : Packing d b) (t u : Picks d b n) (c c' : Answers d b n) :
    Single.first P e t (fill e c) = Single.first P e u (fill e c') := by
  funext i
  rw [display_eq,display_eq]
  unfold report
  simp only [fill,Equiv.apply_symm_apply,Prod.mk.injEq,and_true]
  funext j
  exact (Signed.agree _ _).mpr (same_tie _ _)

#print axioms restore
#print axioms size
#print axioms keep_iff
#print axioms count_keep
#print axioms combine
#print axioms same_first
end OrbArithmetic.Single
