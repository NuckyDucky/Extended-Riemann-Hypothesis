import Mathlib

/-! Finite Hamilton alphabet. The sign is a bit relative to a known axis.
This is an example dictionary distinct from the repeated Delta slots. -/
namespace GrandRH.QWords
open scoped Quaternion
abbrev Code := Bool × Bool × Bool
def one : Code := (false,false,false)
def I : Code := (true,false,false)
def J : Code := (false,true,false)
def K : Code := (true,true,false)
def addr (x : Code) := (x.1,x.2.1)

def mul (x y : Code) : Code :=
  let (a,b,c) := x
  let (d,e,f) := y
  (xor a d, xor b e, xor (xor (xor (xor c f) (a && d)) (b && e)) (b && d))

def decode (x : Code) : ℍ[ℤ] :=
  let s : ℤ := if x.2.2 then -1 else 1
  match addr x with
  | (false,false) => ⟨s,0,0,0⟩
  | (true,false)  => ⟨0,s,0,0⟩
  | (false,true)  => ⟨0,0,s,0⟩
  | (true,true)   => ⟨0,0,0,s⟩

set_option maxHeartbeats 2800000

theorem decode_mul : ∀ x y : Code, decode (mul x y) = decode x * decode y := by
  have h : ∀ x y : Code, let p := decode (mul x y); let q := decode x * decode y
                         p.re = q.re ∧ p.imI = q.imI ∧ p.imJ = q.imJ ∧ p.imK = q.imK := by
    decide +kernel
  intro x y
  obtain ⟨a,b,c,d⟩ := h x y
  ext <;> assumption

theorem probes : ∀ x y : Code,
    (∀ z : Code, (decode (mul x z)).re = (decode (mul y z)).re) ↔ x=y := by
  decide +kernel

theorem one_bit : ∀ x y : Code, addr x = addr y →
    (x = y ↔ x.2.2 = y.2.2) := by decide +kernel

theorem swapped :
    (decode (mul I J)).re = (decode (mul J I)).re ∧
    (decode (mul (mul I J) K)).re = -1 ∧ (decode (mul (mul J I) K)).re = 1 := by
  decide +kernel

def run : List Code → Code → Code
  | [],x => x
  | a::w,x => run w (mul x a)

def energy : List Code → Code → ℤ
  | [],_ => 0
  | a::w,x => (decode (mul x a)).re ^ 2 + energy w (mul x a)

theorem append_run (v w : List Code) (x : Code) :
    run (v++w) x = run w (run v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons a v ih => exact ih (mul x a)

theorem append_energy (v w : List Code) (x : Code) :
    energy (v++w) x = energy v x + energy w (run v x) := by
  induction v generalizing x with
  | nil => simp [energy,run]
  | cons a v ih => simp only [List.cons_append, energy, run, ih, add_assoc]

theorem address_step : ∀ x y a : Code, addr x = addr y →
    addr (mul x a) = addr (mul y a) ∧
    (decode (mul x a)).re ^ 2 = (decode (mul y a)).re ^ 2 := by decide +kernel

theorem address_energy (w : List Code) (x y : Code) (h : addr x = addr y) :
    energy w x = energy w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨ha,hs⟩ := address_step x y a h
    exact congrArg₂ (· + ·) hs (ih _ _ ha)

theorem different_history : run [I,I,I,I] one = run [I,J,J,I] one ∧
    energy [I,I,I,I] one = 2 ∧ energy [I,J,J,I] one = 1 := by decide +kernel

/-- Even outside this alphabet the four scalar probes recover the quaternion. -/
theorem hamilton {R : Type*} [CommRing R] (q : ℍ[R]) :
    (⟨q.re, -(q * (⟨0,1,0,0⟩ : ℍ[R])).re, -(q * (⟨0,0,1,0⟩ : ℍ[R])).re,
           -(q * (⟨0,0,0,1⟩ : ℍ[R])).re⟩ : ℍ[R]) = q := by
  ext <;> simp

#print axioms decode_mul
#print axioms probes
#print axioms one_bit
#print axioms swapped
#print axioms append_run
#print axioms append_energy
#print axioms address_step
#print axioms address_energy
#print axioms different_history
#print axioms hamilton
end GrandRH.QWords
