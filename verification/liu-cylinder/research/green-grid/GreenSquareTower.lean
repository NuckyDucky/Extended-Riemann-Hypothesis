import Mathlib

/-! A fresh unit tangent before each square preserves the whole input in
the dual coefficient. No commutation assumption on the inputs is needed. -/
noncomputable section
namespace GreenSquareTower

def unitTag {R : Type*} [Semiring R] (x : R) : DualNumber R := ⟨x,1⟩

def markedSquare {R : Type*} [Semiring R] (x : R) : DualNumber R :=
  (unitTag x)^2

theorem square_pair {R : Type*} [Semiring R] (x : R) :
    markedSquare x = (⟨x^2,x+x⟩ : DualNumber R) := by
  rw [markedSquare, sq (unitTag x), sq x]
  apply TrivSqZeroExt.ext
  · rfl
  · rw [DualNumber.snd_mul]
    change x * 1 + 1 * x = x+x
    rw [mul_one, one_mul]

def recover {R : Type*} [Ring R] [Algebra ℚ R] (z : DualNumber R) : R :=
  (1/2 : ℚ) • z.snd

theorem recover_square {R : Type*} [Ring R] [Algebra ℚ R] (x : R) :
    recover (markedSquare x) = x := by
  unfold recover
  rw [square_pair]
  change (1/2 : ℚ) • (x+x) = x
  rw [smul_add, ← add_smul]
  norm_num

def Tower (R : Type*) : ℕ → Type _
  | 0 => R
  | n+1 => Tower (DualNumber R) n

def encode {R : Type*} [Ring R] (x : R) : (n : ℕ) → Tower R n
  | 0 => x
  | n+1 => encode (markedSquare x) n

def decode (R : Type*) [Ring R] [Algebra ℚ R] : (n : ℕ) → Tower R n → R
  | 0 => fun x => x
  | n+1 => fun z => recover (decode (DualNumber R) n z)

theorem roundtrip {R : Type*} [Ring R] [Algebra ℚ R] (x : R) (n : ℕ) :
    decode R n (encode x n) = x := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change recover (decode (DualNumber R) n (encode (markedSquare x) n)) = x
    rw [ih, recover_square]

theorem injective (R : Type*) [Ring R] [Algebra ℚ R] (n : ℕ) :
    Function.Injective (fun x : R => encode x n) :=
  Function.LeftInverse.injective (g := decode R n) (fun x => roundtrip x n)

theorem hamilton (x : Quaternion ℝ) (n : ℕ) :
    decode (Quaternion ℝ) n (encode x n) = x :=
  roundtrip x n

#print axioms square_pair
#print axioms recover_square
#print axioms roundtrip
#print axioms injective
#print axioms hamilton
end GreenSquareTower
