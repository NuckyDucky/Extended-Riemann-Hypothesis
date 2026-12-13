import CylinderPadding

/-!
# Replace a signed product by sixteen ordinary indicator products

Each face is a difference of two indicators. The integer tests are
required to kill each indicator product separately. No growth of the
test coefficients occurs when we return to the signed product.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w u v r : ℕ}

abbrev Signs := Bool × Bool × Bool × Bool

def sign (s : Bool) : ℤ := if s then -1 else 1

def indicator (s : Bool) (z : ℤ) : ℤ := if z = sign s then 1 else 0

def bits (s : Bool) (T : Table w u v) : Table w u v :=
  fun a i x => indicator s (T a i x)

def BooleanFace (T : Table w u v) : Prop := ∀ a i x, T a i x = 0 ∨ T a i x = 1

def Ordinary (t : Term w) : Prop :=
  t.u + t.v = w ∧ t.e = 0 ∧ BooleanFace t.t₁ ∧ BooleanFace t.t₂ ∧
    BooleanFace t.t₃ ∧ BooleanFace t.t₄

theorem ordinary_binary {t : Term w} (h : Ordinary t) : Binary t := by
  have small {m n : ℕ} {T : Table w m n} (s : BooleanFace T) (a i x) :
      |T a i x| ≤ 1 := by rcases s a i x with e|e <;> simp [e]
  exact ⟨small h.2.2.1,small h.2.2.2.1,small h.2.2.2.2.1,small h.2.2.2.2.2⟩

def part (t : Term w) (s : Signs) : Term w :=
  ⟨t.u,t.v,t.width,bits s.1 t.t₁,bits s.2.1 t.t₂,bits s.2.2.1 t.t₃,bits s.2.2.2 t.t₄,0⟩

theorem part_ordinary (t : Term w) (s : Signs) : Ordinary (part (pad t) s) := by
  have ok {m n : ℕ} (b : Bool) (T : Table w m n) : BooleanFace (bits b T) := by
    intro a i x
    simp only [bits,indicator]
    split <;> simp
  exact ⟨pad_width t,rfl,ok _ _,ok _ _,ok _ _,ok _ _⟩

def parity (s : Signs) : ℤ := sign s.1 * sign s.2.1 * sign s.2.2.1 * sign s.2.2.2

theorem split_sign {a : ℤ} (ha : |a| ≤ 1) : a = ∑ s, sign s * indicator s a := by
  have h := abs_le.mp ha
  have cases : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases cases with rfl|rfl|rfl <;> norm_num [Fintype.sum_bool,sign,indicator]

theorem split_four {a b c d : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    a*b*c*d = ∑ s : Signs, parity s *
      (indicator s.1 a * indicator s.2.1 b * indicator s.2.2.1 c * indicator s.2.2.2 d) := by
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (split_sign ha) (split_sign hb)) (split_sign hc)) (split_sign hd)).trans ?_
  simp only [Fintype.sum_prod_type,parity,Fintype.sum_bool]
  ring

theorem expand (t : Term w) (ht : Binary t) (x : Quad w) :
    read t x = ∑ s, parity s * read (part t s) x := by
  let L := Label t.u × Label t.u × Label t.v × Label t.v
  let W (s : Signs) (p : L) := parity s *
    (indicator s.1 (t.t₁ x.1.1 p.1 p.2.2.2) *
     indicator s.2.1 (t.t₂ x.1.2 p.1 p.2.2.1) *
     indicator s.2.2.1 (t.t₃ x.2.1 p.2.1 p.2.2.1) *
     indicator s.2.2.2 (t.t₄ x.2.2 p.2.1 p.2.2.2))
  calc
    _ = ∑ p, ∑ s, W s p := by
      unfold read Term.contract
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      exact split_four (ht.1 _ _ _) (ht.2.1 _ _ _) (ht.2.2.1 _ _ _) (ht.2.2.2 _ _ _)
    _ = ∑ s, ∑ p, W s p := sum_comm
    _ = _ := by
      refine sum_congr rfl fun s _ => ?_
      simp only [read,Term.contract,L,Fintype.sum_prod_type,mul_sum,W,bits,part]
      rfl

theorem recover (t : Term w) (ht : Binary t) (f : Quad w → ℤ)
    (h : ∀ s, ∑ x, f x * read (part (pad t) s) x = 0) :
    ∑ x, f x * read t x = 0 := by
  simp_rw [← pad_read t, expand (pad t) (pad_binary ht), mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  simp_rw [mul_left_comm (f _) (parity s)]
  rw [← mul_sum,h,mul_zero]

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.ordinary_binary
#print axioms FieldTarget.CylinderTest.part_ordinary
#print axioms FieldTarget.CylinderTest.split_four
#print axioms FieldTarget.CylinderTest.expand
#print axioms FieldTarget.CylinderTest.recover
