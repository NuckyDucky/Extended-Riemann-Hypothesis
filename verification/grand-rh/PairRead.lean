import Mathlib

/-! Integer Hamilton letters, an oriented pair reader and a reversible bit gate.
The two integer probes are exact. The target update is an additional operation.
No physical model, speedup or prime-distribution premise is assumed. -/
namespace GrandRH.PairRead
open scoped Quaternion
local notation "Q" => ℍ[ℤ]

def letter (a : ℤ) : Q := ⟨1,a,1,0⟩
def reader (q m : ℤ) : Q := ⟨0,q+1,-m,q-1⟩

theorem pair (a b : ℤ) :
    letter a * letter b = ⟨-a*b,a+b,2,a-b⟩ := by
  apply Quaternion.ext <;> simp [letter]
  ring

theorem decode (a b : ℤ) :
    let p := letter a * letter b
    p.imI + p.imK = 2*a ∧ p.imI - p.imK = 2*b := by
  rw [pair]
  dsimp
  constructor <;> ring

theorem lossless {a b u v : ℤ} :
    letter a * letter b = letter u * letter v ↔ a = u ∧ b = v := by
  constructor
  · intro h
    have x := decode a b
    rw [h] at x
    have y := decode u v
    dsimp only at x y
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem oriented (a b q m : ℤ) :
    -(letter a * letter b * reader q m).re = 2*(q*a+b-m) := by
  rw [pair]
  simp [reader]
  ring

theorem moving (f : Q → Q) (mul : ∀ x y, f (x*y) = f x * f y)
    (realpart : ∀ x, (f x).re = x.re) (a b q m : ℤ) :
    -(f (letter a) * f (letter b) * f (reader q m)).re = 2*(q*a+b-m) := by
  rw [← mul, ← mul, realpart, oriented]

theorem internal_axes :
    let i := letter 1 - letter 0
    let j := letter 0 - 1
    i = ⟨0,1,0,0⟩ ∧ j = ⟨0,0,1,0⟩ ∧ i*j = ⟨0,0,0,1⟩ := by
  dsimp [letter]
  refine ⟨?_,?_,?_⟩ <;> apply Quaternion.ext <;> norm_num

theorem short_collision (b : ℤ) :
    letter 0 * letter b * letter 0 * letter b = letter b * letter 0 * letter b * letter 0 := by
  apply Quaternion.ext <;> simp [letter] <;> ring

theorem long_collision :
    letter 0 ^ 4 = -4 ∧ letter 0 ^ 4 * letter 1 = letter 1 * letter 0 ^ 4 := by
  have c : letter 0 ^ 4 = -4 := by
    apply Quaternion.ext <;> norm_num [letter, pow_succ, Quaternion.re_natCast]
  refine ⟨c,?_⟩
  rw [c]
  noncomm_ring

def probe (a b : Bool) : Bool :=
  decide (-(letter a.toNat * letter b.toNat).re = 1)

theorem truth (a b : Bool) : probe a b = (a && b) := by
  cases a <;> cases b <;> decide +kernel

abbrev Bits := Bool × Bool × Bool
def toggle (x : Bits) : Bits := (x.1, x.2.1, xor x.2.2 (probe x.1 x.2.1))

theorem toffoli (a b t : Bool) :
    toggle (a,b,t) = (a,b,xor t (a && b)) := by simp [toggle, truth]

theorem undo : Function.Involutive toggle := by
  rintro ⟨a,b,t⟩
  simp [toffoli]

def perm : Equiv.Perm Bits := ⟨toggle,toggle,undo,undo⟩

theorem nand (a b : Bool) : (perm (a,b,true)).2.2 = !(a && b) := by
  change (toggle (a,b,true)).2.2 = _
  simp [toffoli]

theorem flip (t : Bool) : (perm (true,true,t)).2.2 = !t := by
  change (toggle (true,true,t)).2.2 = _
  simp [toffoli]

#print axioms pair
#print axioms decode
#print axioms lossless
#print axioms oriented
#print axioms moving
#print axioms internal_axes
#print axioms short_collision
#print axioms long_collision
#print axioms truth
#print axioms toffoli
#print axioms undo
#print axioms perm
#print axioms nand
#print axioms flip

end GrandRH.PairRead
