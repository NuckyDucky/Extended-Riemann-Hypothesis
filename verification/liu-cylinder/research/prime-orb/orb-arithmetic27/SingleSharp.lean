import SingleSubtotal

/-! ## The first-third subtotal is a smallest possible supplementary alphabet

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

def flags (x : Block d) : Ix d → Bool := fun i => (x i).1

def supply (c : Ix d → Bool) : Block d := fun i => (c i,false,false)

variable [IsAlgClosed P] [CharP P 277]

theorem depends {x y : Block d} (s t : EndAt d) (h : flags x = flags y) :
    subtotal (parts P x s) = subtotal (parts P y t) := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases h₀ : k.val < 3^d
  · rw [ite_eq_left h₀,ite_eq_left h₀]
    have hw : weights d (lift x) k.val = weights d (lift y) k.val := by
      simp only [weights, Nat.div_eq_of_lt h₀, ↓reduceIte]
      let j := Shear.digits d (k.val%3^d)
      change (lift x j).1 = (lift y j).1
      by_cases hj : j.length = d
      · simp only [lift, dite_eq_left hj, triple]
        exact congrArg sign (congrFun h ⟨j,hj⟩)
      · simp only [lift,dite_eq_right hj]
    simp only [parts,hw,pulse P s k.val k.isLt,pulse P t k.val k.isLt]
  · rw [ite_eq_right h₀,ite_eq_right h₀]

def reserve (t : Block d → EndAt d) (x : Block d) := subtotal (parts P x (t x))

theorem exact_size (t : Block d → EndAt d) :
    Nat.card (Set.range (reserve P t)) = 2^(3^d) := by
  let a : Block d → Set.range (reserve P t) := fun x => ⟨_,x,rfl⟩
  refine le_antisymm ?_ (extra P t a ?_)
  · have onto : Function.Surjective (a ∘ supply) := by
      rintro ⟨_,x,rfl⟩
      refine ⟨flags x,Subtype.ext ?_⟩
      exact depends P (t (supply (flags x))) (t x) (by rfl)
    have c := Nat.card_le_card_of_surjective _ onto
    simpa [Nat.card_eq_fintype_card,Fintype.card_fun,Ix] using c
  · intro x y h g
    exact recover P h (congrArg Subtype.val g)

theorem optimal (t : Block d → EndAt d) {X : Type} [Finite X] (f : Block d → X)
    (correct : ∀ x y, plain (parts P x (t x)) = plain (parts P y (t y)) → f x = f y → x = y) :
    Nat.card (Set.range (reserve P t)) ≤ Nat.card (Set.range f) := by
  rw [exact_size]
  exact extra P t (fun x => (⟨f x,x,rfl⟩ : Set.range f))
    (fun x y h g => correct x y h (congrArg Subtype.val g))

#print axioms depends
#print axioms exact_size
#print axioms optimal
end OrbArithmetic.Single
