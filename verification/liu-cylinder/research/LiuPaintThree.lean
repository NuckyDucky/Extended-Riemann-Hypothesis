import LiuPaintBlock

/-! Reduce the integral entries of the normalized blocks at three.
On balanced rows the oriented block is multiplication by a nonzero
square-zero element. On the full row space its cube vanishes. -/
namespace FieldTarget.PaintBlock.Three
open Matrix

abbrev F := ZMod 3
abbrev V := Fin 3 → F

def step (x : V) (i : Fin 3) : F := ∑ j, (D i j : F) * x j
def gram (x : V) (i : Fin 3) : F := ∑ j, (T i j : F) * x j
def encode (a b : F) : V := ![a-b,-a-b,-b]
def cycle (x : V) : V := ![x 1,x 2,x 0]

theorem every_row (x : V) (hx : x 0 + x 1 + x 2 = 0) :
    encode (x 0 - x 2) (-x 2) = x := by
  have h : ∀ a b c : F, a+b+c=0 → ∀ i : Fin 3, encode (a-c) (-c) i = ![a,b,c] i :=
    by decide +kernel
  funext i
  rw [h _ _ _ hx]
  fin_cases i <;> rfl

theorem coordinates : ∀ a b : F, encode a b 0 + encode a b 1 + encode a b 2 = 0 ∧
    encode a b 0 - encode a b 2 = a ∧ -(encode a b 2) = b := by decide +kernel

theorem action (a b : F) : step (encode a b) = encode 0 a ∧
    gram (encode a b) = 0 ∧ cycle (encode a b) = encode a (b-a) := by
  have h : ∀ a b : F, ∀ i : Fin 3, step (encode a b) i = encode 0 a i ∧
      gram (encode a b) i = 0 ∧ cycle (encode a b) i = encode a (b-a) i := by decide +kernel
  exact ⟨funext fun i => (h a b i).1,funext fun i => (h a b i).2.1,
    funext fun i => (h a b i).2.2⟩

theorem nilpotent (x : V) (hx : x 0 + x 1 + x 2 = 0) : step (step x) = 0 := by
  rw [← every_row x hx,(action _ _).1,(action _ _).1]
  funext i
  fin_cases i <;> rfl

theorem survives : step (encode 1 0) ≠ 0 := by
  intro h
  have he := congrFun h 0
  exact (by decide +kernel : step (encode 1 0) 0 ≠ 0) he

/-- The cube, rather than the square, vanishes on unrestricted triples. -/
theorem full (x : V) : step (step x) = gram x ∧ step (gram x) = 0 := by
  have h : ∀ a b c : F, ∀ i : Fin 3, step (step ![a,b,c]) i = gram ![a,b,c] i ∧
    step (gram ![a,b,c]) i = 0 := by decide +kernel
  have e : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact ⟨funext fun i => (h _ _ _ i).1,funext fun i => (h _ _ _ i).2⟩

theorem square_survives : step (step ![1,0,0]) 0 = 1 := by decide +kernel

end FieldTarget.PaintBlock.Three
#print axioms FieldTarget.PaintBlock.Three.action
#print axioms FieldTarget.PaintBlock.Three.nilpotent
#print axioms FieldTarget.PaintBlock.Three.survives
#print axioms FieldTarget.PaintBlock.Three.full
