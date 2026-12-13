import CylinderCounts

/-!
# The obstruction as two collections of ordered cylinder inputs

An ordinary product counts all choices of the four hidden indices
for which the four corresponding mask bits are one. The target counts
pairs of equal words. Multiplicities in the two collections are natural
numbers bounded separately at each input.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w r C : ℕ}

/-- The four adjacent constraints share their indices in cyclic order. -/
def loops (t : Term w) (x : Quad w) : ℕ :=
  ∑ i, ∑ k, ∑ a, ∑ b,
    if t.t₁ x.1.1 i b = 1 ∧ t.t₂ x.1.2 i a = 1 ∧
        t.t₃ x.2.1 k a = 1 ∧ t.t₄ x.2.2 k b = 1 then 1 else 0

def matchBit (x : Quad w) : ℕ := if x.1 = x.2 then 1 else 0

theorem loops_eq (t : Term w) (h : Ordinary t) (x : Quad w) :
    (loops t x : ℤ) = read t x := by
  simp only [loops,Nat.cast_sum,read,Term.contract]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rcases h.2.2.1 x.1.1 i b with p|p <;> rcases h.2.2.2.1 x.1.2 i a with q|q <;>
    rcases h.2.2.2.2.1 x.2.1 k a with s|s <;> rcases h.2.2.2.2.2 x.2.2 k b with u|u <;>
    simp [p,q,s,u]

theorem matchBit_eq (x : Quad w) : (matchBit x : ℤ) = target x := by
  simp [matchBit,target,Prod.ext_iff]

def total (m Y : Quad w → ℕ) := ∑ x, m x * Y x

def Collision (C : ℕ) (t : Fin r → Term w) : Prop :=
  ∃ m n : Quad w → ℕ, (∀ x, m x ≤ 2^(C*w)) ∧ (∀ x, n x ≤ 2^(C*w)) ∧
    (∀ j, total m (loops (t j)) = total n (loops (t j))) ∧
    total m matchBit ≠ total n matchBit

theorem total_eq {m n Y : Quad w → ℕ} {f Z : Quad w → ℤ}
    (hf : ∀ x, f x = (m x : ℤ) - n x) (hz : ∀ x, (Y x : ℤ) = Z x) :
    (∑ x, f x * Z x = 0) ↔ total m Y = total n Y := by
  have a : ∑ x, f x * Z x = (total m Y : ℤ) - total n Y := by
    simp only [total,Nat.cast_sum,Nat.cast_mul,hf,hz,sub_mul,sum_sub_distrib]
  rw [a,sub_eq_zero,Int.ofNat_inj]

theorem collision_iff (t : Fin r → Term w) (ht : ∀ j, Ordinary (t j)) :
    Collision C t ↔ Separates C t := by
  constructor
  · rintro ⟨m,n,hm,hn,same,diff⟩
    let f (x : Quad w) := (m x : ℤ) - n x
    have eq (x) : f x = (m x : ℤ) - n x := rfl
    refine ⟨f,fun x => ?_,fun j => (total_eq eq (loops_eq _ (ht j))).mpr (same j),
      fun h => diff ((total_eq eq matchBit_eq).mp h)⟩
    have a : (m x : ℤ) ≤ 2^(C*w) := by exact_mod_cast hm x
    have b : (n x : ℤ) ≤ 2^(C*w) := by exact_mod_cast hn x
    unfold f
    rw [abs_le]
    omega
  · rintro ⟨f,hf,hz,ne⟩
    let m (x) := (f x).toNat
    let n (x) := (-f x).toNat
    have eq (x) : f x = (m x : ℤ) - n x := by unfold m n; omega
    refine ⟨m,n,fun x => ?_,fun x => ?_,fun j => (total_eq eq (loops_eq _ (ht j))).mp (hz j),
      fun h => ne ((total_eq eq matchBit_eq).mpr h)⟩
    · have a := abs_le.mp (hf x)
      have b : (m x : ℤ) ≤ 2^(C*w) := by unfold m; omega
      exact_mod_cast b
    · have a := abs_le.mp (hf x)
      have b : (n x : ℤ) ≤ 2^(C*w) := by unfold n; omega
      exact_mod_cast b

def Collisions : Prop :=
  ∃ C D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop,
    ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) →
    (∀ j, Ordinary (t j)) → Independent t → Dense t → Collision C t

theorem collisions_iff_counts : Collisions ↔ Counts := by
  constructor
  · rintro ⟨C,D,hD,late⟩
    exact ⟨C,D,hD,late.mono fun _ h r t hr ht li ok =>
      (collision_iff t ht).mp (h r t hr ht li ok)⟩
  · rintro ⟨C,D,hD,late⟩
    exact ⟨C,D,hD,late.mono fun _ h r t hr ht li ok =>
      (collision_iff t ht).mpr (h r t hr ht li ok)⟩

theorem collisions_iff : Collisions ↔ RootedPrice.Obstruction :=
  collisions_iff_counts.trans counts_iff

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.loops_eq
#print axioms FieldTarget.CylinderTest.matchBit_eq
#print axioms FieldTarget.CylinderTest.collision_iff
#print axioms FieldTarget.CylinderTest.collisions_iff_counts
#print axioms FieldTarget.CylinderTest.collisions_iff
