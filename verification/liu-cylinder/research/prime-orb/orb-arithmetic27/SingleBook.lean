import SinglePulse
import ChannelReports

/-! ## Exact class counts from the single 277 cylinder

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

/-- The stored data, with the incomplete block kept literally. -/
def retain (e : Packing d b) (t : Picks d b n) (x : Words b n) (i : Fin n) :
    (Slots d b → Pieces d) × Tail d b :=
  (fun j => parts P ((e (x i)).1 j) (t x i j), (e (x i)).2)

def first (e : Packing d b) (t : Picks d b n) (x : Words b n) (i : Fin n) :=
  (fun j => plain ((retain P e t x i).1 j), (retain P e t x i).2)

def both (e : Packing d b) (t : Picks d b n) (x : Words b n) (i : Fin n) :=
  (fun j => (plain ((retain P e t x i).1 j), turned ((retain P e t x i).1 j)),
   (retain P e t x i).2)

variable [IsAlgClosed P] [CharP P 277]

theorem display_eq (e : Packing d b) (t : Picks d b n) (x : Words b n) (i : Fin n) :
    first P e t x i = (report e x i,(e (x i)).2) := by
  refine Prod.ext ?_ rfl
  exact funext fun j => plain_eq P _ (t x i j)

theorem decode (e : Packing d b) (t u : Picks d b n) {x y : Words b n}
    (h : both P e t x = both P e u y) : x = y := by
  funext i
  apply e.injective
  have tail := congrArg Prod.snd (congrFun h i)
  refine Prod.ext (funext fun j => ?_) tail
  have hh := congrFun (congrArg Prod.fst (congrFun h i)) j
  exact identify P (s:=t x i j) (t:=u y i j) (congrArg Prod.fst hh) (congrArg Prod.snd hh)

theorem retained (e : Packing d b) (t u : Picks d b n) {x y : Words b n}
    (h : retain P e t x = retain P e u y) : x = y := by
  apply decode P e t u
  unfold both
  rw [h]

open OrbArithmetic.Spectrum
theorem same (e : Packing d b) (t u : Picks d b n) (x y : Words b n) :
    first P e t x = first P e u y ↔ ∀ i, key e (x i) = key e (y i) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [display_eq,display_eq]
  unfold report key
  rw [Prod.mk.injEq,Prod.mk.injEq,funext_iff,funext_iff]
  refine and_congr (forall_congr' fun j => ?_) Iff.rfl
  rw [Signed.agree]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

open OrbArithmetic.Channel (count_by price)
open Real
theorem count_first (e : Packing d b) (t : Picks d b n) :
    Nat.card (Set.range (first P e t)) = room d b ^ n := by
  let g := fun (x : Words b n) i => key e (x i)
  have surj : Function.Surjective g := (onto_key e).comp_left
  have eq : ∀ x y, first P e t x = first P e t y ↔ g x = g y :=
    fun x y => (same P e t t x y).trans funext_iff.symm
  rw [count_by _ _ surj eq,Nat.card_eq_fintype_card,Fintype.card_fun,size,Fintype.card_fin]

theorem count_both (e : Packing d b) (t : Picks d b n) :
    Nat.card (Set.range (both P e t)) = (2^b)^n := by
  have hi : Function.Injective (both P e t) := fun _ _ => decode P e t t
  rw [count_by (both P e t) id Function.surjective_id (fun _ _ => hi.eq_iff)]
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card]

variable [NeZero n]
theorem first_price (e : Packing d b) (t : Picks d b n) :
    price (first P e t) n = log (room d b)/100 := by
  unfold price
  rw [count_first,Nat.cast_pow,log_pow,mul_div_cancel_left₀ _ (by exact_mod_cast (NeZero.pos n).ne' : (n:ℝ) ≠ 0)]

theorem both_price (e : Packing d b) (t : Picks d b n) :
    price (both P e t) n = b * log 2 / 100 := by
  unfold price
  rw [count_both,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,
    mul_div_cancel_left₀ _ (by exact_mod_cast (NeZero.pos n).ne' : (n:ℝ) ≠ 0)]
  norm_num

#print axioms display_eq
#print axioms decode
#print axioms retained
#print axioms same
#print axioms count_first
#print axioms count_both
#print axioms first_price
#print axioms both_price
end OrbArithmetic.Single
