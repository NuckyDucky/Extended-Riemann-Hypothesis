import CylinderRank

/-!
# Three adjacent faces of the cylinder

The cost of testing the middle face is at most the product of the
rational ranks of the two outside faces. Only the original integer
columns and rows are sampled.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w : ℕ}

def third (t : Term w) (a : Label w) (x : Label t.v) (k : Label t.u) :=
  t.t₃ a k x

def cost (t : Term w) (a : Label w) := dim (t.t₁ a) * dim (third t a)

def sandwich (t : Term w) (a b : Label w) (y : Label t.v) (k : Label t.u) :=
  ∑ i, ∑ x, t.t₁ a i y * t.t₂ b i x * t.t₃ a k x

theorem to_first (t : Term w) (a : Label w) (f : Label w → ℤ)
    (y : Label t.v) (k : Label t.u) :
    ∑ b, f b * sandwich t a b y k =
      ∑ i, (∑ b, ∑ x, f b * t.t₂ b i x * t.t₃ a k x) * t.t₁ a i y := by
  simp only [sandwich,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

theorem to_third (t : Term w) (a : Label w) (f : Label w → ℤ)
    (y : Label t.v) (k : Label t.u) :
    ∑ b, f b * sandwich t a b y k =
      ∑ x, (∑ b, ∑ i, f b * t.t₁ a i y * t.t₂ b i x) * third t a x k := by
  simp only [sandwich,mul_sum,sum_mul,third]
  rw [sum_comm (s := (univ : Finset (Label t.v)))]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem to_fourth (t : Term w) (a d : Label w) (f : Label w → ℤ) :
    ∑ b, f b * t.contract a b a d =
      ∑ k, ∑ y, (∑ b, f b * sandwich t a b y k) * t.t₄ d k y := by
  have h (b : Label w) :
      t.contract a b a d = ∑ k, ∑ y, sandwich t a b y k * t.t₄ d k y := by
    simp only [Term.contract,sandwich,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm (s := (univ : Finset (Label t.v)))]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [h]
  simp only [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem choose_entries (t : Term w) (a : Label w) :
    ∃ p : Fin (cost t a) → Label t.v × Label t.u, ∀ f : Label w → ℤ,
      (∀ z, ∑ b, f b * sandwich t a b (p z).1 (p z).2 = 0) →
        ∀ d, ∑ b, f b * t.contract a b a d = 0 := by
  obtain ⟨l,left⟩ := select (t.t₁ a)
  obtain ⟨r,right⟩ := select (third t a)
  let e := Fintype.equivFinOfCardEq (α := Fin (dim (t.t₁ a)) × Fin (dim (third t a)))
    (show _ = cost t a by simp [cost])
  refine ⟨fun z => (l (e.symm z).1,r (e.symm z).2),?_⟩
  intro f hf d
  have basis (i j) : ∑ b, f b * sandwich t a b (l i) (r j) = 0 := by
    simpa only [Equiv.symm_apply_apply] using hf (e (i,j))
  have extend (i) (k : Label t.u) : ∑ b, f b * sandwich t a b (l i) k = 0 := by
    rw [to_third]
    apply right
    intro j
    rw [← to_third]
    exact basis i j
  rw [to_fourth]
  refine sum_eq_zero fun k _ => sum_eq_zero fun y _ => ?_
  rw [to_first]
  apply mul_eq_zero_of_left
  apply left
  intro i
  rw [← to_first]
  exact extend i k

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.to_first
#print axioms FieldTarget.CylinderTest.to_third
#print axioms FieldTarget.CylinderTest.to_fourth
#print axioms FieldTarget.CylinderTest.choose_entries
