import PrimeOrbRectangle29

noncomputable section
namespace PrimeOrb.Assist.Ones

open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Rectangle
open scoped Classical

variable {w : ℕ}

def family (w : ℕ) (j : Fin (w+1)) : Term w :=
  ⟨w - j.val, j.val, by omega,
   fun _ _ _ => 1, fun _ _ _ => 1, fun _ _ _ => 1, fun _ _ _ => 1, 0⟩

theorem binary (w : ℕ) (j : Fin (w+1)) : Binary (family w j) := by
  simp [Binary, family]

/-- A point within one unit of the centre pays at least a half. -/
private theorem nearby (j : Fin (w+1)) (s d : ℕ)
    (hl : s ≤ 2*j.val+d) (hr : 2*j.val ≤ s+d) :
    2^(2*w-d) ≤ load (family w j) s := by
  simp only [load, family]
  apply le_min <;> apply Nat.pow_le_pow_right (by decide : 0 < 2) <;> omega

theorem coverage (w : ℕ) (s : ℕ) (hs : s ≤ 2*w) :
    2^(2*w) ≤ ∑ j, load (family w j) s := by
  let j : Fin (w+1) := ⟨s/2, by omega⟩
  have hj : j.val = s/2 := rfl
  by_cases he : s = 2*j.val
  · exact (nearby j s 0 (by omega) (by omega)).trans
      (single_le_sum (f := fun i => load (family w i) s)
        (fun _ _ => Nat.zero_le _) (mem_univ j))
  let k : Fin (w+1) := ⟨s/2+1, by omega⟩
  have hk : k.val = s/2+1 := rfl
  have hjk : j ≠ k := fun h => by have := congrArg Fin.val h; omega
  calc
    2^(2*w) = 2^(2*w-1) + 2^(2*w-1) := by
      rw [← Nat.mul_two, ← pow_succ, show 2*w-1+1 = 2*w by omega]
    _ ≤ ∑ i ∈ ({j,k} : Finset (Fin (w+1))), load (family w i) s := by
      rw [sum_insert (by simp [hjk] : j ∉ ({k} : Finset (Fin (w+1)))), sum_singleton]
      exact Nat.add_le_add (nearby j s 1 (by omega) (by omega))
        (nearby k s 1 (by omega) (by omega))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem constant_read (j : Fin (w+1)) (x y : Quad w) :
    read (family w j) x = read (family w j) y := rfl

theorem separates (hw : 0 < w) : Separates 0 (family w) := by
  let a : Label w := ⟨0, by positivity⟩
  let b : Label w := ⟨1, one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hw.ne'⟩
  have hab : a ≠ b := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let p : Quad w := ((a,a),(a,a))
  let q : Quad w := ((a,a),(b,a))
  let f (x : Quad w) : ℤ := (if p = x then 1 else 0) - (if q = x then 1 else 0)
  have eval (g : Quad w → ℤ) : ∑ x, f x * g x = g p - g q := by
    simp [f, sub_mul, ite_mul, sum_sub_distrib]
  refine ⟨f, ?_, fun j => ?_, ?_⟩
  · intro x
    unfold f
    split_ifs <;> norm_num
  · rw [eval, constant_read j p q, sub_self]
  · rw [eval]
    simp [p, q, target, hab]

theorem limitation (hw : 0 < w) :
    (∀ j, Binary (family w j)) ∧
    (∀ s ≤ 2*w, 2^(2*w) ≤ ∑ j, load (family w j) s) ∧
    Separates 0 (family w) :=
  ⟨binary w, coverage w, separates hw⟩

#print axioms binary
#print axioms coverage
#print axioms constant_read
#print axioms separates
#print axioms limitation

end PrimeOrb.Assist.Ones
