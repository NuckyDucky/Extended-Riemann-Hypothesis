import SingleSharp

/-! ## Exactly which signs the subtotal remembers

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

/-- For the exceptional row take opposite first and second signs.
For every other row take all three signs equal. -/
def tie (c : Ix d → Bool) : Block d := fun i =>
  if SignCount.node true i then (c i,!(c i),false) else (c i,c i,c i)

lemma flags_tie (c : Ix d → Bool) : flags (tie c) = c := by
  funext i
  simp only [flags,tie]
  split <;> rfl

lemma same_tie (c c' : Ix d → Bool) : obs true (tie c) = obs true (tie c') := by
  apply (obsEq ..).mpr
  intro i
  unfold tie
  cases SignCount.node true i <;> cases c i <;> cases c' i <;> rfl

variable [IsAlgClosed P] [CharP P 277]

lemma tie_plain (c c' : Ix d → Bool) (s t : EndAt d) :
    plain (parts P (tie c) s) = plain (parts P (tie c') t) := by
  rw [plain_eq,plain_eq]
  exact (Signed.agree _ _).mpr (same_tie c c')

theorem subtotal_iff {x y : Block d} (s t : EndAt d) :
    subtotal (parts P x s) = subtotal (parts P y t) ↔ flags x = flags y := by
  refine ⟨fun h => ?_,depends P s t⟩
  have h₁ := depends P s s (x:=tie (flags x)) (y:=x) (flags_tie _)
  have h₂ := depends P t t (x:=tie (flags y)) (y:=y) (flags_tie _)
  have e := recover P (tie_plain P (flags x) (flags y) s t) (h₁.trans (h.trans h₂.symm))
  simpa only [flags_tie] using congrArg flags e

theorem uniform (t : Block d → EndAt d) (x : Block d) :
    Nat.card {y : Block d // reserve P t x = reserve P t y} = 4^(3^d) := by
  let f : {y : Block d // reserve P t x = reserve P t y} → (Ix d → Bool × Bool) :=
    fun y i => (y.val i).2
  have bij : Function.Bijective f := by
    constructor
    · intro y z h
      have hu := (subtotal_iff P (x:=y.val) (y:=z.val) (t y.val) (t z.val)).mp
        (y.property.symm.trans z.property)
      exact Subtype.ext (funext fun i => Prod.ext (congrFun hu i) (congrFun h i))
    · intro w
      let y : Block d := fun i => ((x i).1,w i)
      exact ⟨⟨y,(subtotal_iff P (t x) (t y)).mpr rfl⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij)]
  simp [Nat.card_eq_fintype_card,Ix]

#print axioms flags_tie
#print axioms same_tie
#print axioms tie_plain
#print axioms subtotal_iff
#print axioms uniform
end OrbArithmetic.Single
