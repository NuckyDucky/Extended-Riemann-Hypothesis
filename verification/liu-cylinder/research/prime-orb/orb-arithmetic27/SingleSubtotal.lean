import SingleBook

/-! ## What must be retained before addition

Uses Prime Orb counts in OrbReturns and the cyclic observations in OrbLastMask.
-/
noncomputable section
namespace OrbArithmetic.Single
open OrbDelay OrbDelay.Cyclic OrbDelay.SignCount ThreeLetters OrbCounts
open OrbArithmetic.Signed OrbArithmetic.Cylinders
open DelayedWords CompleteLevels
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
set_option linter.concreteInstances false
variable {d b n : ℕ}
variable (P : Type) [Field P]

def subtotal (p : Pieces d) := ∑ k, if k.val < 3^d then p k else 0

theorem subtotal_eq (p : Pieces d) : turned p = plain p + subtotal p := by
  unfold turned plain subtotal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k.val < 3^d
  · rw [ite_eq_left h,ite_eq_left h]
    funext j
    have hz : (3 : ZMod 3) = 0 := by exact_mod_cast ZMod.natCast_self 3
    change -(p k j) = p k j + p k j
    linear_combination -(p k j) * hz
  · rw [ite_eq_right h,ite_eq_right h,add_zero]

variable [IsAlgClosed P] [CharP P 277]

theorem recover {x y : Block d} {s t : EndAt d}
    (h : plain (parts P x s) = plain (parts P y t))
    (g : subtotal (parts P x s) = subtotal (parts P y t)) : x = y := by
  apply identify P h
  rw [subtotal_eq,subtotal_eq,h,g]

def worst (d : ℕ) : Block d := fun i => bad (SignCount.node true i)

theorem lost (d : ℕ) (t : Block d → EndAt d) :
    Nat.card {x : Block d // plain (parts P (worst d) (t (worst d))) = plain (parts P x (t x))}
      = 2^(3^d) := by
  have eq : (fun x => plain (parts P (worst d) (t (worst d))) = plain (parts P x (t x))) =
      (fun x => obs true (worst d) = obs true x) := by
    funext x
    rw [plain_eq,plain_eq]
    exact propext (Signed.agree _ _)
  rw [eq]
  change Nat.card (Fiber true (worst d)) = _
  have card {X : Type} {i : Fintype X} {k : ℕ}
      (h : @Fintype.card X i = k) : Nat.card X = k :=
    (@Nat.card_eq_fintype_card X i).trans h
  exact card (attained d true)

/-- Any supplement distinguishing the original block on top of this total
has at least this many distinct answers, already on one fiber. -/
theorem extra {X : Type} [Finite X] (t : Block d → EndAt d) (f : Block d → X)
    (correct : ∀ x y, plain (parts P x (t x)) = plain (parts P y (t y)) → f x = f y → x = y) :
    2^(3^d) ≤ Nat.card X := by
  rw [← lost P d t]
  exact Nat.card_le_card_of_injective (fun x => f x.val)
    (fun x y h => Subtype.ext (correct _ _ (x.property.symm.trans y.property) h))

theorem discarded (d : ℕ) (t : Block d → EndAt d) :
    ¬ ∃ f : RingVec (d+1) → RingVec (d+1),
      ∀ x, f (plain (parts P x (t x))) = subtotal (parts P x (t x)) := by
  rintro ⟨f,h⟩
  have a := extra P t (fun _ => ()) (fun x y ht _ =>
    recover P ht (by rw [← h,← h,ht]))
  have small : 2^(3^d) ≤ 1 := by simp at a
  exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by positivity : 3^d ≠ 0)).not_ge small

#print axioms subtotal_eq
#print axioms recover
#print axioms lost
#print axioms extra
#print axioms discarded
end OrbArithmetic.Single
