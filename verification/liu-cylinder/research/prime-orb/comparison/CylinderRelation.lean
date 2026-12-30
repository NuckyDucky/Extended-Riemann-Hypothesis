import CylinderShop

/-!
# Short integer tests on the cylinder

Keep the cyclic order of the four external letters. The two sums below
take values in the integers. The decoder reads the crossed diagonal.
The local table format comes from OpenAI math, Tensor/Diagonal/PatchCrossing,
Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


abbrev Pair (w : ℕ) := Label w × Label w
abbrev Quad (w : ℕ) := Pair w × Pair w

variable {w r C : ℕ}

def target (x : Quad w) : ℤ := if x.1.1 = x.2.1 ∧ x.1.2 = x.2.2 then 1 else 0

def read (t : Term w) (x : Quad w) : ℤ :=
  t.contract x.1.1 x.1.2 x.2.1 x.2.2

theorem read_bound (t : Term w) (h : Binary t) (x : Quad w) :
    |read t x| ≤ 2 ^ (2*w) :=
  column_bound h ((x.1.1,x.2.1),(x.1.2,x.2.2))

theorem card_pair (w : ℕ) : Fintype.card (Pair w) = 2 ^ (2*w) := by
  simp [Pair, Label, two_mul, pow_add]

theorem card_quad (w : ℕ) : Fintype.card (Quad w) = 2 ^ (4*w) := by
  rw [show 4*w = 2*w+2*w by omega, pow_add]
  simp [Quad, Pair, Label, two_mul, pow_add]

/-- A signed combination of input rows annihilates all local tables
while its sum over the crossed diagonal survives. -/
def Separates (C : ℕ) (t : Fin r → Term w) : Prop :=
  ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
    (∀ j, ∑ x, f x * read (t j) x = 0) ∧ ∑ x, f x * target x ≠ 0

def Tests (C D w : ℕ) : Prop :=
  ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) →
    (∀ j, Binary (t j)) → Separates C t

def Separation : Prop :=
  ∃ C D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop, Tests C D w

theorem larger {B : ℕ} {t : Fin r → Term w} (h : Separates C t) (hB : C ≤ B) :
    Separates B t := by
  obtain ⟨f,hf,hz,hn⟩ := h
  exact ⟨f,fun x => (hf x).trans (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_right _ hB)),hz,hn⟩

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.larger
