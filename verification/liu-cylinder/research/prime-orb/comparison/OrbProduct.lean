import CylinderRelation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Multiplication of signed four-site tests

External letters and each pair of hidden ports are joined separately.
The four faces retain their cyclic order. In particular each factor can
use its own split of the two hidden widths. All four signs are retained.
-/

noncomputable section
namespace PrimeOrb.Product
open FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset

set_option maxHeartbeats 1100000
set_option maxRecDepth 4500

variable {w v u s p q : ℕ}

def join (w v : ℕ) : Label w × Label v ≃ Label (w+v) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 w v).symm)

theorem join_iff (x y : Label w) (a b : Label v) :
    join w v (x,a) = join w v (y,b) ↔ x = y ∧ a = b := by
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

def pair (w v : ℕ) : Pair w × Pair v ≃ Pair (w+v) where
  toFun r := (join w v (r.1.1,r.2.1),join w v (r.1.2,r.2.2))
  invFun x := (((join w v).symm x.1 |>.1,(join w v).symm x.2 |>.1),
    ((join w v).symm x.1 |>.2,(join w v).symm x.2 |>.2))
  left_inv := by intro r; simp
  right_inv := by intro x; simp

def row (w v : ℕ) : Quad w × Quad v ≃ Quad (w+v) where
  toFun r := (pair w v (r.1.1,r.2.1),pair w v (r.1.2,r.2.2))
  invFun x := (((pair w v).symm x.1 |>.1,(pair w v).symm x.2 |>.1),
    ((pair w v).symm x.1 |>.2,(pair w v).symm x.2 |>.2))
  left_inv := by intro r; simp
  right_inv := by intro x; simp

theorem target_row (x : Quad w) (y : Quad v) :
    target (row w v (x,y)) = target x * target y := by
  simp only [target,row,pair,Equiv.coe_fn_mk,join_iff]
  by_cases h : x.1.1 = x.2.1 <;> by_cases i : x.1.2 = x.2.2 <;> simp [h,i]

def table (a : Table w u p) (b : Table v s q) : Table (w+v) (u+s) (p+q) :=
  fun x i j =>
    a ((join w v).symm x).1 ((join u s).symm i).1 ((join p q).symm j).1 *
    b ((join w v).symm x).2 ((join u s).symm i).2 ((join p q).symm j).2

theorem signs {a : Table w u p} {b : Table v s q}
    (ha : ∀ x i j, |a x i j| ≤ 1) (hb : ∀ x i j, |b x i j| ≤ 1) :
    ∀ x i j, |table a b x i j| ≤ 1 := by
  intro x i j
  rw [table,abs_mul]
  exact (mul_le_mul (ha ..) (hb ..) (abs_nonneg _) zero_le_one).trans (by norm_num)

def product (a : Term w) (b : Term v) : Term (w+v) :=
  ⟨a.u+b.u,a.v+b.v,by have := a.width; have := b.width; omega,
    table a.t₁ b.t₁, table a.t₂ b.t₂, table a.t₃ b.t₃, table a.t₄ b.t₄, a.e+b.e⟩

theorem binary_product {a : Term w} {b : Term v} (ha : Binary a) (hb : Binary b) :
    Binary (product a b) :=
  ⟨signs ha.1 hb.1,signs ha.2.1 hb.2.1,signs ha.2.2.1 hb.2.2.1,signs ha.2.2.2 hb.2.2.2⟩

theorem distribute (f : Label (u+s) → ℤ) (g : Label u → ℤ) (h : Label s → ℤ)
    (e : ∀ i j, f (join u s (i,j)) = g i * h j) :
    ∑ k, f k = (∑ i, g i) * (∑ j, h j) := by
  rw [← (join u s).sum_comp, Fintype.sum_prod_type, sum_mul_sum]
  simp only [e]

theorem read_product (a : Term w) (b : Term v) (x : Quad w) (y : Quad v) :
    read (product a b) (row w v (x,y)) = read a x * read b y := by
  simp only [FieldTarget.CylinderTest.read,Term.contract,product,row,pair,Equiv.coe_fn_mk]
  refine distribute _ _ _ fun i I => ?_
  refine distribute _ _ _ fun j J => ?_
  refine distribute _ _ _ fun k K => ?_
  refine distribute _ _ _ fun m M => ?_
  simp only [table,Equiv.symm_apply_apply]
  ring

/-- The tail column fixes one diagonal row and uses no hidden bits. -/
def point (a : Pair w) : Term w :=
  ⟨0,0,Nat.zero_le _,fun x _ _ => if x=a.1 then 1 else 0,
    fun x _ _ => if x=a.2 then 1 else 0,fun x _ _ => if x=a.1 then 1 else 0,
    fun x _ _ => if x=a.2 then 1 else 0,0⟩

theorem point_signs (a : Pair w) : Binary (point a) := by
  simp only [Binary,point]
  refine ⟨?_,?_,?_,?_⟩ <;> intro x i j <;> split <;> norm_num

theorem point_value (x : Quad w) (a : Pair w) :
    read (point a) x = if x.1 = a ∧ x.2 = a then 1 else 0 := by
  simp [FieldTarget.CylinderTest.read,point,Term.contract,Prod.ext_iff,mul_ite,ite_and]
  split_ifs <;> rfl

theorem point_sum (x : Quad w) : ∑ a, read (point a) x = target x := by
  rw [sum_eq_single x.1]
  · rw [point_value]
    simp [target,Prod.ext_iff,eq_comm]
  · intro a _ ne
    rw [point_value, ite_eq_right (fun h => ne h.1.symm)]
  · simp

end PrimeOrb.Product
end
#print axioms PrimeOrb.Product.target_row
#print axioms PrimeOrb.Product.binary_product
#print axioms PrimeOrb.Product.read_product
#print axioms PrimeOrb.Product.point_signs
#print axioms PrimeOrb.Product.point_sum
