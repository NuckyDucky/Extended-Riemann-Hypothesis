import OrbLastMask
import OrbSigned

/-!
## The literal 277 and 139 contributions, before the two sums
Every complete block and each lane may choose different admissible
terminals, even as a function of the entire tuple. The displays are
independent of those choices. Any last short block is sent literally.
-/
noncomputable section
namespace OrbArithmetic.Cylinders
open OrbDelay OrbDelay.Cyclic OrbDelay.SignCount ThreeLetters OrbCounts
open Signed
set_option maxRecDepth 5000
set_option maxHeartbeats 900000
set_option linter.concreteInstances false

abbrev Words (r n : ℕ) := Fin n → ZMod (2^r)
abbrev Slots (d r : ℕ) := Fin (r / 3^(d+1))
abbrev Tail (d r : ℕ) := Fin (2^(r % 3^(d+1)))
abbrev Total (d : ℕ) := RingVec (d+1) × RingVec (d+1)
abbrev Parts (d : ℕ) := Fin (3^(d+1)) → Total d

structure Ends (d : ℕ) where
  a : ℕ → ℕ
  b : ℕ → ℕ
  ha : ∀ r < 3^(d+1), inside (a r)
  hb : ∀ r < 3^(d+1), inside (b r)

def ordinary (d : ℕ) : Ends d :=
  ⟨fun _ => 1,fun _ => 1,fun _ _ => rfl,fun _ _ => rfl⟩

abbrev Choices (d r n : ℕ) := Words r n → Fin n → Slots d r → Ends d

variable {d r n : ℕ}
variable (P R : Type) [Field P] [Field R]

/-- Each value is a pair of transformed individual contributions.
The second applies the sign rule to the measured last mask. -/
def part (x : Block d) (t : Ends d) : Parts d := fun k =>
  let u := (family277 P d t.a) k
  let v := (family139 R d t.b) k
  let w := weights d (lift x) k
  (w • sample (d+1) (OrbDigit.chain (OrbDigit.rule (d+1) true (address (d+1) u)) u),
    action d true v w)

def addParts (p : Parts d) : Total d := (∑ k, (p k).1, ∑ k, (p k).2)

def before (e : Packing d r) (t : Choices d r n) (w : Words r n) (i : Fin n) :
    (Slots d r → Parts d) × Tail d r :=
  (fun j => part P R ((e (w i)).1 j) (t w i j), (e (w i)).2)

def totals (e : Packing d r) (t : Choices d r n) (w : Words r n) (i : Fin n) :
    (Slots d r → Total d) × Tail d r :=
  (fun j => addParts ((before P R e t w i).1 j), (before P R e t w i).2)

def first (e : Packing d r) (t : Choices d r n) (w : Words r n) (i : Fin n) :=
  (fun j => ((totals P R e t w i).1 j).1, (totals P R e t w i).2)

variable [IsAlgClosed P] [IsAlgClosed R] [CharP P 277] [CharP R 139]

theorem formula (x : Block d) (t : Ends d) :
    addParts (part P R x t) = (one x,display d true (invertFirst (lift x))) := by
  have h := (arithmetic P R d true (lift x) t.a t.b t.ha t.hb).1
  have k := auto139 P R d true (lift x) t.b t.hb
  unfold observe at h
  unfold auto at k
  rw [← Fin.sum_univ_eq_sum_range] at h k
  exact Prod.ext h k

theorem parts_identify (x y : Block d) (s t : Ends d)
    (h : addParts (part P R x s) = addParts (part P R y t)) : x = y := by
  rw [formula,formula] at h
  have w := signed_match d true (lift x) (lift y) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have inj : Function.Injective triple := by unfold Function.Injective; decide +kernel
  funext j
  obtain ⟨j,hj⟩ := j
  apply inj
  simpa only [lift,dite_eq_left hj] using w j hj

theorem identifies (e : Packing d r) (s t : Choices d r n) {u v : Words r n}
    (h : totals P R e s u = totals P R e t v) : u = v := by
  funext i
  apply e.injective
  have tail := congrArg Prod.snd (congrFun h i)
  refine Prod.ext (funext fun j => ?_) tail
  exact parts_identify P R _ _ (s u i j) (t v i j)
    (congrFun (congrArg Prod.fst (congrFun h i)) j)

theorem injective (e : Packing d r) (t : Choices d r n) :
    Function.Injective (totals P R e t) := fun _ _ h => identifies P R e t t h

theorem access (e : Packing d r) (t : Choices d r n) :
    Function.Injective (before P R e t) := by
  intro u v h
  apply injective P R e t
  unfold totals
  rw [h]

theorem first_eq (e : Packing d r) (t : Choices d r n) (u : Words r n) (i : Fin n) :
    first P R e t u i = (report e u i, (e (u i)).2) := by
  refine Prod.ext ?_ rfl
  funext j
  have hi := congrArg Prod.fst (formula P R ((e (u i)).1 j) (t u i j))
  exact hi

#print axioms formula
#print axioms identifies
#print axioms access
#print axioms first_eq
end OrbArithmetic.Cylinders
