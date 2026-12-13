import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Positivity

/-!
# Exact binary cost of a symmetric interval

A single negative place carries the sign. The remaining places encode the
nonnegative residue, so the same slots work for both orientations.
-/
namespace FieldTarget.OrbitBinary

/-- Number of ordinary places below the negative place. -/
def depth (M : ℕ) := Nat.log 2 (2*M)

abbrev Slots (M : ℕ) := Option (Fin (depth M))

/-- The top place is just large enough to dominate the radius. -/
theorem capacity (M : ℕ) : M < 2 ^ depth M := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*M)
  rw [pow_succ] at h
  unfold depth
  omega

theorem top_le {M : ℕ} (hM : 0 < M) : 2 ^ depth M ≤ 2*M :=
  Nat.pow_log_le_self 2 (by omega : 2*M ≠ 0)

theorem count (M : ℕ) : Fintype.card (Slots M) = depth M + 1 := by
  simp [Slots]

/-- Any injective binary encoding of the whole interval needs at least this many slots. -/
theorem minimal {M : ℕ} (hM : 0 < M) {I : Type*} [Fintype I]
    (f : ℤ → I → Fin 2) (hf : ∀ a b : ℤ, |a| ≤ M → |b| ≤ M → f a = f b → a = b) :
    Fintype.card (Slots M) ≤ Fintype.card I := by
  classical
  let z (i : Fin (2*M+1)) : ℤ := (i.val : ℤ) - M
  have hz (i) : |z i| ≤ M := by
    rw [abs_le]
    unfold z
    omega
  have hinj : Function.Injective (fun i => f (z i)) := by
    intro i j e
    have eq := hf _ _ (hz i) (hz j) e
    unfold z at eq
    exact Fin.ext (by omega)
  have h := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin] at h
  rw [count]
  exact Nat.log_lt_of_lt_pow (by omega : 2*M ≠ 0) h

def coeff (M : ℕ) : Slots M → ℤ
  | none => -(2 ^ depth M)
  | some i => 2 ^ i.val

theorem coeff_le {M : ℕ} (hM : 0 < M) (i : Slots M) : |coeff M i| ≤ (2:ℤ)*M := by
  have ht : (2:ℤ)^depth M ≤ 2*M := by exact_mod_cast top_le hM
  cases i with
  | none => simpa [coeff] using ht
  | some i =>
    simp only [coeff, abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^i.val)]
    exact (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) i.isLt.le).trans ht

private def residue (M : ℕ) (z : ℤ) : ℕ :=
  (if z < 0 then z + (2:ℤ)^depth M else z).toNat

def bit (M : ℕ) (z : ℤ) : Slots M → Fin 2
  | none => if z < 0 then 1 else 0
  | some i => finFunctionFinEquiv.symm
      ⟨residue M z % 2^depth M, Nat.mod_lt _ (by positivity)⟩ i

/-- Exact reconstruction, including both endpoints of the symmetric interval. -/
theorem decode {M : ℕ} (z : ℤ) (hz : |z| ≤ M) :
    ∑ i : Slots M, ((bit M z i).val : ℤ) * coeff M i = z := by
  have ht : (M:ℤ) < 2^depth M := by exact_mod_cast capacity M
  rw [abs_le] at hz
  have hr : residue M z < 2^depth M := by
    suffices (residue M z : ℤ) < 2^depth M by exact_mod_cast this
    unfold residue
    split <;> omega
  have hlo : ∑ i : Fin (depth M), (bit M z (some i)).val * 2^i.val = residue M z := by
    rw [← finFunctionFinEquiv_apply]
    simp only [bit, Equiv.apply_symm_apply, Nat.mod_eq_of_lt hr]
  have hcast : ∑ i : Fin (depth M), ((bit M z (some i)).val : ℤ) * 2^i.val = residue M z := by
    exact_mod_cast hlo
  rw [Fintype.sum_option]
  refine (congrArg (_ + ·) hcast).trans ?_
  by_cases h : z < 0 <;> simp [bit, coeff, residue, h] <;> omega

end FieldTarget.OrbitBinary

#print axioms FieldTarget.OrbitBinary.capacity
#print axioms FieldTarget.OrbitBinary.top_le
#print axioms FieldTarget.OrbitBinary.count
#print axioms FieldTarget.OrbitBinary.minimal
#print axioms FieldTarget.OrbitBinary.coeff_le
#print axioms FieldTarget.OrbitBinary.decode
