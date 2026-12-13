import CylinderSplit

/-!
# Restoring the low bit with a sign

Each coarse input has sixteen lifts. A function of any three sites
has alternating sum zero. The two equalities in the cylinder force
the two pairs of bits to match. All four surviving signs are positive.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r C : ℕ}

def insertBit (b : Bool) : Site w := fun x => digit w (b,x)

def liftBits (s : Signs) (x : Quad w) : Quad (w+1) :=
  ((insertBit s.1 x.1.1,insertBit s.2.1 x.1.2),
   (insertBit s.2.2.1 x.2.1,insertBit s.2.2.2 x.2.2))

def regroup (w : ℕ) : Signs × Quad w ≃ Quad (w+1) where
  toFun p := liftBits p.1 p.2
  invFun x :=
    let a := (digit w).symm x.1.1
    let b := (digit w).symm x.1.2
    let c := (digit w).symm x.2.1
    let d := (digit w).symm x.2.2
    ((a.1,b.1,c.1,d.1),((a.2,b.2),(c.2,d.2)))
  left_inv p := by simp [liftBits,insertBit]
  right_inv x := by simp [liftBits,insertBit]

def alternating (f : Quad w → ℤ) (y : Quad (w+1)) :=
  parity ((regroup w).symm y).1 * f ((regroup w).symm y).2

theorem values (f : Quad w → ℤ) (s : Signs) (x : Quad w) :
    alternating f (liftBits s x) = parity s * f x := by
  change alternating f (regroup w (s,x)) = _
  simp [alternating]

theorem alternate_sum (f : Quad w → ℤ) (Y : Quad (w+1) → ℤ) :
    ∑ y, alternating f y * Y y =
      ∑ x, f x * ∑ s, parity s * Y (liftBits s x) := by
  rw [← (regroup w).sum_comp (fun y => alternating f y * Y y),Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  change alternating f (liftBits s x) * Y (liftBits s x) = _
  rw [values]
  ring

def Local (Y : Quad w → ℤ) : Prop :=
  (∀ a b c d, Y ((a,b),(c,d)) = Y ((0,b),(c,d))) ∨
  (∀ a b c d, Y ((a,b),(c,d)) = Y ((a,0),(c,d))) ∨
  (∀ a b c d, Y ((a,b),(c,d)) = Y ((a,b),(0,d))) ∨
  (∀ a b c d, Y ((a,b),(c,d)) = Y ((a,b),(c,0)))

theorem invisible (f : Quad w → ℤ) (Y : Quad (w+1) → ℤ) (h : Local Y) :
    ∑ y, alternating f y * Y y = 0 := by
  rw [alternate_sum]
  refine sum_eq_zero fun x _ => mul_eq_zero_of_right _ ?_
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,liftBits,parity,sign]
  rcases h with e|e|e|e <;> simp only [e] <;> norm_num <;> ring

theorem bit_target (s : Signs) (x : Quad w) :
    target (liftBits s x) =
      if s.1 = s.2.2.1 ∧ s.2.1 = s.2.2.2 then target x else 0 := by
  simp only [liftBits,target,insertBit,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  split_ifs <;> tauto

theorem visible (f : Quad w → ℤ) :
    ∑ y, alternating f y * target y = 4 * ∑ x, f x * target x := by
  rw [alternate_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp [Fintype.sum_prod_type,parity,bit_target,sign]
  ring

def Centered (C : ℕ) (t : Fin r → Term w) : Prop :=
  ∃ f : Quad w → ℤ, (∀ x, |f x| ≤ 2^(C*w)) ∧
    (∀ j, ∑ x, f x * read (t j) x = 0) ∧ (∑ x, f x * target x ≠ 0) ∧
    ∀ Y, Local Y → ∑ x, f x * Y x = 0

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.values
#print axioms FieldTarget.CylinderTest.alternate_sum
#print axioms FieldTarget.CylinderTest.invisible
#print axioms FieldTarget.CylinderTest.bit_target
#print axioms FieldTarget.CylinderTest.visible
