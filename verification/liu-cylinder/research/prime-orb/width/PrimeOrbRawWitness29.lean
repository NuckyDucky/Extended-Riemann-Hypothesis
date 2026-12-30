import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fintype.Prod

/-!
# One unrestricted crossing column

The external row order, the four slots of the contraction and the integer
separation test follow FieldTarget.CylinderTest and AxisTables. The local
table arrangement follows OpenAI math, Tensor/Diagonal/PatchCrossing,
Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Raw omits the inequality on u and v. No statement here refutes a test
restricted to legal terms.
-/
noncomputable section
namespace PrimeOrb.RawWitness

abbrev Label (k : ℕ) := Fin (2 ^ k)
abbrev Pair (k : ℕ) := Label k × Label k
abbrev Quad (k : ℕ) := Pair k × Pair k
abbrev Table (k u v : ℕ) := Label k → Label u → Label v → ℤ

structure Raw (k : ℕ) where
  u : ℕ
  v : ℕ
  t₁ : Table k u v
  t₂ : Table k u v
  t₃ : Table k u v
  t₄ : Table k u v

variable {k r : ℕ}

def target (q : Quad k) : ℤ :=
  if q.1.1 = q.2.1 ∧ q.1.2 = q.2.2 then 1 else 0

def read (t : Raw k) (q : Quad k) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    t.t₁ q.1.1 i b * t.t₂ q.1.2 i a * t.t₃ q.2.1 j a * t.t₄ q.2.2 j b

def Binary (t : Raw k) : Prop :=
  (∀ x i a, |t.t₁ x i a| ≤ 1) ∧ (∀ x i a, |t.t₂ x i a| ≤ 1) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 1) ∧ (∀ x i a, |t.t₄ x i a| ≤ 1)

def Bits (t : Raw k) : Prop :=
  (∀ x i a, t.t₁ x i a = 0 ∨ t.t₁ x i a = 1) ∧
  (∀ x i a, t.t₂ x i a = 0 ∨ t.t₂ x i a = 1) ∧
  (∀ x i a, t.t₃ x i a = 0 ∨ t.t₃ x i a = 1) ∧
  (∀ x i a, t.t₄ x i a = 0 ∨ t.t₄ x i a = 1)

def Separates (C : ℕ) (t : Fin r → Raw k) : Prop :=
  ∃ f : Quad k → ℤ, (∀ q, |f q| ≤ 2^(C*k)) ∧
    (∀ j, ∑ q, f q * read (t j) q = 0) ∧ ∑ q, f q * target q ≠ 0

def Tests (C D k : ℕ) : Prop :=
  ∀ (r : ℕ) (t : Fin r → Raw k), r ≤ 2^(k/D) →
    (∀ j, Binary (t j)) → Separates C t

def encode (k : ℕ) : Pair k ≃ Label (2*k) :=
  Fintype.equivOfCardEq (by simp [Pair, Label, two_mul, pow_add])

def origin (k : ℕ) : Label (2*k) := ⟨0, Nat.two_pow_pos _⟩

def column (k : ℕ) : Raw k where
  u := 2*k
  v := k
  t₁ x i b := if i = encode k (x,b) then 1 else 0
  t₂ y i a := if i = encode k (a,y) then 1 else 0
  t₃ z j a := if j = origin k ∧ a = z then 1 else 0
  t₄ w j b := if j = origin k ∧ b = w then 1 else 0

theorem bits (k : ℕ) : Bits (column k) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro x i a <;> simp only [column] <;> split <;> simp

theorem binary (k : ℕ) : Binary (column k) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro x i a <;> simp only [column] <;> split <;> simp

/-- The only possibly contributing indices are i=(x,w), j=0, a=z, b=w.
The second table then tests the equality (x,w)=(z,y). -/
theorem read_eq (q : Quad k) : read (column k) q = target q := by
  rcases q with ⟨⟨x,y⟩,z,w⟩
  change (∑ i : Label (2*k), ∑ j : Label (2*k), ∑ a : Label k, ∑ b : Label k,
      (if i = encode k (x,b) then (1:ℤ) else 0) *
      (if i = encode k (a,y) then 1 else 0) *
      (if j = origin k ∧ a = z then 1 else 0) *
      (if j = origin k ∧ b = w then 1 else 0)) =
    if x = z ∧ y = w then 1 else 0
  rw [Finset.sum_eq_single_of_mem (encode k (x,w)) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem (origin k) (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
        · by_cases h : y = w
          · subst w
            simp
          · simp [h, Ne.symm h]
        · intro b _ hb
          simp [hb]
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · intro j _ hj
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hj]
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = w
    · subst b
      simp [hi]
    · simp [hb]

def singleton (k : ℕ) : Fin 1 → Raw k := fun _ => column k

theorem annihilator (f : Quad k → ℤ)
    (h : ∀ j, ∑ q, f q * read (singleton k j) q = 0) :
    ∑ q, f q * target q = 0 := by
  simpa only [singleton, read_eq] using h 0

theorem failure (C k : ℕ) : ¬ Separates C (singleton k) := by
  rintro ⟨f,_,h,ne⟩
  exact ne (annihilator f h)

theorem raw_witness (A D k : ℕ) :
    1 ≤ 2^(k/D) ∧
    (∀ j, Bits (singleton k j)) ∧ (∀ j, Binary (singleton k j)) ∧
    (∀ j q, read (singleton k j) q = target q) ∧
    (∀ j q, |read (singleton k j) q| ≤ 1) ∧
    (∀ j q, |read (singleton k j) q| ≤ 2^(2*k)) ∧
    ¬ Separates (2*A+3) (singleton k) ∧
    (∀ j, (singleton k j).u = 2*k ∧ (singleton k j).v = k ∧
      (singleton k j).u + (singleton k j).v = 3*k ∧
      ((singleton k j).u + (singleton k j).v ≤ k ↔ k = 0)) := by
  have hq (j : Fin 1) (q : Quad k) : |read (singleton k j) q| ≤ 1 := by
    rw [singleton, read_eq, target]
    split <;> simp
  refine ⟨Nat.two_pow_pos _, fun _ => bits k, fun _ => binary k, fun _ => read_eq,
    hq, fun j q => (hq j q).trans (one_le_pow₀ (by decide)), failure _ _, ?_⟩
  intro j
  refine ⟨rfl,rfl,?_,?_⟩
  · change 2*k+k = 3*k
    omega
  · change 2*k+k ≤ k ↔ k = 0
    omega

theorem raw_tests_fail (C D k : ℕ) : ¬ Tests C D k :=
  fun h => failure C k (h 1 (singleton k) (Nat.two_pow_pos _) (fun _ => binary k))

theorem oversized (k : ℕ) (hk : 0 < k) (j : Fin 1) :
    k < (singleton k j).u + (singleton k j).v := by
  simp only [singleton, column]
  omega

end PrimeOrb.RawWitness
end

#print axioms PrimeOrb.RawWitness.read_eq
#print axioms PrimeOrb.RawWitness.annihilator
#print axioms PrimeOrb.RawWitness.raw_witness
#print axioms PrimeOrb.RawWitness.raw_tests_fail
#print axioms PrimeOrb.RawWitness.oversized
