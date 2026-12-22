import GreenProjection
import GreenWaveEnergy

/-! Recursively paint the combined signal. Each generation is a family
indexed by node and exponent. Its next generation can select any finite
ordered list of input occurrences. There is no global largest exponent. -/
noncomputable section
namespace GreenWavePaint
open Finset RecursivePaint GreenPaint

/-- Each node chooses its own sources, exponents and orders. The same source
can occur more than once and can also occur at several different nodes. -/
structure Rule (V I Y : Type) where
  tags : List I
  distinct : tags.Nodup
  source : I → V
  exponent : I → Y
  orderMinusTwo : I → ℕ
  layers : List ℕ

variable {V I Y R : Type} [Fintype I] [DecidableEq I] [Semiring R]

def Rule.payload (r : Rule V I Y) (A : V → Y → R) (i : I) : R :=
  A (r.source i) (r.exponent i)

def Rule.record (r : Rule V I Y) (A : V → Y → R) :=
  wrap (word r.orderMinusTwo (r.payload A) r.tags) r.layers

def Rule.read (r : Rule V I Y) (A : V → Y → R) (i : I) : R :=
  coeff r.orderMinusTwo (unwrap _ r.layers (r.record A)) {i}

theorem Rule.read_eq (r : Rule V I Y) (A : V → Y → R) (i : I) (hi : i ∈ r.tags) :
    r.read A i = A (r.source i) (r.exponent i) := by
  rw [Rule.read, Rule.record, roundtrip, read_word _ _ _ r.distinct hi]
  rfl

/-- The input operation can carry its own power convention, such as
natural powers on quaternion-valued functions. -/
def family (pow : R → Y → R) (seed : V → R) (rules : ℕ → V → Rule V I Y) :
    ℕ → V → Y → R
  | 0 => fun v y => pow (seed v) y
  | n+1 => fun v y =>
      let r := rules n v
      pow (∑ i ∈ r.tags.toFinset, r.read (family pow seed rules n) i) y

/-- Computing the next generation through the nested marks agrees with
summing the requested input powers first, then applying the new exponent. -/
theorem step (pow : R → Y → R) (seed : V → R) (rules : ℕ → V → Rule V I Y)
    (n : ℕ) (v : V) (y : Y) :
    let r := rules n v
    family pow seed rules (n+1) v y =
      pow (∑ i ∈ r.tags.toFinset, family pow seed rules n (r.source i) (r.exponent i)) y := by
  intro r
  rw [family]
  exact congrArg (fun x => pow x y)
    (sum_congr rfl fun i hi => r.read_eq _ i (List.mem_toFinset.mp hi))

/-- A nilpotent order belongs to the tag. It does not erase the value
carried by that tag, even if the stored exponent equals that order. -/
theorem reserved [Nontrivial R] (r : Rule V I ℕ) (A : V → ℕ → R)
    (i : I) (hi : i ∈ r.tags) (hy : r.exponent i = r.orderMinusTwo i + 2) :
    (mark r.orderMinusTwo i : Paint r.orderMinusTwo R) ≠ 0 ∧
    (mark r.orderMinusTwo i : Paint r.orderMinusTwo R) ^ r.exponent i = 0 ∧
    r.read A i = A (r.source i) (r.exponent i) := by
  refine ⟨?_, (exact_order _ _ _).mpr hy.ge, r.read_eq A i hi⟩
  intro e
  have h := (exact_order r.orderMinusTwo i 1 (R := R)).mp (by rw [pow_one, e])
  omega

section Signal
variable {C : Type}

/-- The root is the signed sum. Its powers operate pointwise on the whole
signal. A separate node can retain any desired earlier power. -/
def wave (seed : V → C → ℝ) (rules : ℕ → V → Rule V I ℕ) :=
  family (fun (x : C → ℝ) (y : ℕ) => x ^ y) seed rules

theorem wave_power (seed : V → C → ℝ) (rules : ℕ → V → Rule V I ℕ)
    (n : ℕ) (v : V) (y : ℕ) (i : C) :
    wave seed rules n v y i = (wave seed rules n v 1 i) ^ y := by
  cases n <;> simp only [wave, family, Pi.pow_apply, pow_one]

theorem signed_root {κ : Type} (s : C → Finset κ) (c : V → κ → ℝ)
    (rules : ℕ → V → Rule V I ℕ) (v : V) (y : ℕ) (i : C) :
    wave (fun v j => ∑ p ∈ s j, c v p) rules 0 v y i =
      (∑ p ∈ s i, c v p) ^ y := by
  simp only [wave, family, Pi.pow_apply]

/-- The second degree retains every ordered pair, including both cross
terms of two different sources. -/
theorem cross_terms {κ : Type} (s : C → Finset κ) (c : V → κ → ℝ)
    (rules : ℕ → V → Rule V I ℕ) (v : V) (i : C) :
    wave (fun v j => ∑ p ∈ s j, c v p) rules 0 v 2 i =
      ∑ p ∈ s i, ∑ q ∈ s i, c v p * c v q := by
  rw [signed_root, sq, sum_mul]
  simp only [mul_sum]

/-- At every generation the first two power readings give an upper bound
for the joining cost of that very generation. -/
theorem wave_cost (seed : V → C → ℝ) (rules : ℕ → V → Rule V I ℕ)
    (n : ℕ) (v : V) (s : Finset C) (h : C → ℝ) (hh : ∀ i ∈ s, 0 ≤ h i) :
    let A := wave seed rules n v
    let D := ∑ i ∈ s, h i * A 1 i
    let J := GreenJoin.cost s (fun i => h i * A 1 i)
    4 * J * (J + |D|) ≤ (∑ i ∈ s, h i) * (∑ i ∈ s, h i * A 2 i) - D^2 := by
  intro A D J
  have two : ∀ i, A 2 i = (A 1 i)^2 := wave_power seed rules n v 2
  simp only [two]
  exact GreenWaveEnergy.bound s h (A 1) hh

end Signal

#print axioms Rule.read_eq
#print axioms step
#print axioms reserved
#print axioms wave_power
#print axioms signed_root
#print axioms cross_terms
#print axioms wave_cost
end GreenWavePaint
