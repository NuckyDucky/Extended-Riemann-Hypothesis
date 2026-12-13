import CylinderWire
import AxisTables
import Mathlib.Tactic.Positivity

/-!
# Two ways of reading a four-site matrix product

We use the integer table format of OpenAI math, Tensor/Diagonal/PatchCrossing
(0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0). We group the
entries in two directions and allow a different choice for each term.
-/
namespace FieldTarget.CylinderShop
open Matrix Finset AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
noncomputable section
variable {w : ℕ}

/-- A local table seen at one letter is a rectangular matrix. -/
def face {u v : ℕ} (a : Table w u v) (x : Label w) :
    Matrix (Label u) (Label v) ℤ := Matrix.of (a x)

def top (t : Term w) (a b : Label w) := (face t.t₂ b)ᵀ * face t.t₁ a
def bottom (t : Term w) (c d : Label w) := (face t.t₄ d)ᵀ * face t.t₃ c

private theorem reorder {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (f : I → J → K → L → ℤ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  have h : (∑ p : I × J, ∑ q : K × L, f p.1 p.2 q.1 q.2) =
      ∑ q : K × L, ∑ p : I × J, f p.1 p.2 q.1 q.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

theorem around (t : Term w) (a b c d : Label w) :
    t.contract a b c d = (top t a b * bottom t c d).trace := by
  simp only [top, bottom, face, Term.contract, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [reorder]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Reflection fixes the first and third sites. -/
def flip (t : Term w) : Term w :=
  ⟨t.v,t.u,(Nat.add_comm _ _).trans_le t.width,
    (fun x i j => t.t₁ x j i), (fun x i j => t.t₄ x j i),
    (fun x i j => t.t₃ x j i), (fun x i j => t.t₂ x j i), t.e⟩

theorem flip_binary {t : Term w} (h : Binary t) : Binary (flip t) :=
  ⟨fun x i j => h.1 x j i, fun x i j => h.2.2.2 x j i,
    fun x i j => h.2.2.1 x j i, fun x i j => h.2.1 x j i⟩

theorem flip_eq (t : Term w) (a b c d : Label w) :
    (flip t).contract a d c b = t.contract a b c d := by
  simp only [Term.contract, flip]
  rw [reorder, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem trace_split (t : Term w) (a b c d : Label w) :
    t.contract a b c d =
    ∑ k : Label t.v × Label t.v, top t a b k.1 k.2 * bottom t c d k.2 k.1 := by
  rw [around, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

theorem small_top {t : Term w} (h : Binary t) (a b : Label w) (i j : Label t.v) :
    |top t a b i j| ≤ 2^w := by
  rw [top, Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Label t.u, (1:ℤ) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      rw [abs_mul]
      exact (mul_le_mul (h.2.1 b k i) (h.1 a k j) (abs_nonneg _) zero_le_one).trans (by norm_num)
    _ = 2^t.u := by simp [Label]
    _ ≤ _ := pow_le_pow_right₀ (by decide) ((Nat.le_add_right _ _).trans t.width)

end
end FieldTarget.CylinderShop

#print axioms FieldTarget.CylinderShop.around
#print axioms FieldTarget.CylinderShop.flip_binary
#print axioms FieldTarget.CylinderShop.flip_eq
#print axioms FieldTarget.CylinderShop.trace_split
#print axioms FieldTarget.CylinderShop.small_top
