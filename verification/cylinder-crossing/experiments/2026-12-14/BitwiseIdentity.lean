import Lean

/-! Independent bitwise determinant and contrast identities.
These are local integer identities, not a proof of BalancedCounts.
No upstream tensor imports. The word recurrence uses a fixed family only. -/

namespace CylinderBitwise

abbrev Quad := Bool × Bool × Bool × Bool

def bit (a : Bool) : Int := if a then 1 else 0

def P : Quad → Int
  | (a,b,c,d) => if a = d ∧ b = c then 1 else 0

def Q : Quad → Int
  | (a,b,c,d) => (bit b - bit a) * (bit d - bit c)

def Y : Quad → Int
  | (a,b,c,d) => if a = c ∧ b = d then 1 else 0

theorem bit_identity (x : Quad) : P x + Q x = Y x := by
  rcases x with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def term (choice : Bool) : Quad → Int := if choice then Q else P

def diff (side fixed : Bool) (T : Quad → Int) : Int :=
  if side then
    T (false,false,fixed,false) - T (false,false,fixed,true)
      - T (false,true,fixed,false) + T (false,true,fixed,true)
  else
    T (false,false,false,fixed) - T (false,false,true,fixed)
      - T (true,false,false,fixed) + T (true,false,true,fixed)

def contrast (side choice : Bool) (T : Quad → Int) : Int :=
  diff side false T + (if choice then 1 else -1) * diff side true T

theorem contrast_delta (side choice other : Bool) :
    contrast side choice (term other) = (if choice = other then 2 else 0) := by
  cases side <;> cases choice <;> cases other <;> decide

def selector (choice other : Bool) : Int :=
  term other (if choice then (false,true,false,true) else (false,false,false,false))

theorem selector_delta (choice other : Bool) :
    selector choice other = (if choice = other then 1 else 0) := by
  cases choice <;> cases other <;> decide

def wordCross : List Quad → Int
  | [] => 1
  | x :: xs => Y x * wordCross xs

def expand : List Quad → Int
  | [] => 1
  | x :: xs => P x * expand xs + Q x * expand xs

theorem word_expansion (xs : List Quad) : expand xs = wordCross xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [expand, wordCross, ih, ← Int.add_mul, bit_identity]

def tailProbe : List (Bool × Bool) → Int
  | [] => 1
  | (a,b) :: xs => selector a b * tailProbe xs

def agrees : List (Bool × Bool) → Bool
  | [] => true
  | (a,b) :: xs => (a == b) && agrees xs

theorem tailProbe_eq (xs : List (Bool × Bool)) :
    tailProbe xs = (if agrees xs then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [tailProbe, selector_delta, agrees, ih]

theorem dual_pairing (a b c d : Bool) (xs : List (Bool × Bool)) :
    contrast false a (term c) * contrast true b (term d) * tailProbe xs =
      (if a = c ∧ b = d ∧ agrees xs = true then 4 else 0) := by
  rw [contrast_delta, contrast_delta, tailProbe_eq]
  by_cases h : agrees xs = true <;>
    cases a <;> cases b <;> cases c <;> cases d <;> simp [h]

#print axioms bit_identity
#print axioms contrast_delta
#print axioms selector_delta
#print axioms word_expansion
#print axioms tailProbe_eq
#print axioms dual_pairing

end CylinderBitwise
