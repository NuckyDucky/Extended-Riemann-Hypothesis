import SingleKeep

/-! ## The exact price of a supplement for the whole packed reading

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

theorem fill_injective (e : Packing d b) : Function.Injective (fill (n:=n) e) :=
  Function.LeftInverse.injective (restore e)

theorem hard_size (e : Packing d b) :
    Nat.card (Set.range (fill (n:=n) e)) = 2^(missed d b*n) := by
  rw [Nat.card_coe_set_eq,Set.ncard_range_of_injective (fill_injective _),size]

variable [IsAlgClosed P] [CharP P 277]

theorem supplement (e : Packing d b) (t : Picks d b n)
    {X : Type} (f : Words b n → X)
    (decode : ∀ x y, Single.first P e t x = Single.first P e t y → f x = f y → x = y) :
    2^(missed d b*n) ≤ Nat.card (Set.range f) := by
  rw [← size]
  refine Nat.card_le_card_of_injective
    (fun c => (⟨f (fill e c),fill e c,rfl⟩ : Set.range f)) ?_
  intro c c' h
  exact fill_injective e (decode _ _ (same_first P e t t _ _) (congrArg Subtype.val h))

theorem minimum (e : Packing d b) (t u : Picks d b n)
    {X : Type} (f : Words b n → X)
    (decode : ∀ x y, Single.first P e t x = Single.first P e t y → f x = f y → x = y) :
    Nat.card (Set.range (keep P e u)) ≤ Nat.card (Set.range f) :=
  (count_keep P e u).le.trans (supplement P e t f decode)

theorem biggest (e : Packing d b) (t : Picks d b n) (c : Answers d b n) :
    Nat.card {x : Words b n // Single.first P e t x = Single.first P e t (fill e c)}
      = 2^(missed d b*n) := by
  rw [← count_keep P e t]
  let f : {x : Words b n // Single.first P e t x = Single.first P e t (fill e c)} →
      Set.range (keep P e t) := fun x => ⟨_,x.val,rfl⟩
  have h : Function.Bijective f := by
    constructor
    · intro x y hx
      exact Subtype.ext (combine P e t t (x.property.trans y.property.symm)
        (congrArg Subtype.val hx))
    · rintro ⟨_,x,rfl⟩
      exact ⟨⟨fill e (rows e x),same_first P e t t _ _⟩,
        Subtype.ext ((keep_iff P e t t).mpr (restore e (rows e x)))⟩
  exact Nat.card_congr (Equiv.ofBijective f h)

open Real
theorem keep_price [NeZero n] (e : Packing d b) (t : Picks d b n) :
    Channel.price (keep P e t) n = missed d b * log 2 / 100 := by
  unfold Channel.price
  rw [count_keep,Nat.cast_pow,log_pow,Nat.cast_mul,mul_right_comm,
    mul_div_cancel_right₀ _ (by exact_mod_cast (NeZero.pos n).ne' : (n:ℝ) ≠ 0)]
  norm_num

#print axioms fill_injective
#print axioms hard_size
#print axioms supplement
#print axioms minimum
#print axioms biggest
#print axioms keep_price
end OrbArithmetic.Single
