import RecoveryMatrix
import CylinderWire

/-!
# A simultaneous cylinder and Taylor index

Use the column of the evaluation matrix for a monomial and the cylinder
word for an arithmetic channel. Their product is a single vector. Its
reader uses the inverse Vandermonde row and the normalized class dual.
All pairings are bilinear. A transpose here does not conjugate entries.
-/
noncomputable section
namespace FieldTarget.Recovery.Joint

open CylinderWire Matrix
abbrev Slot (k l : ℕ) := Fin (k+1) × Word l

variable {k l : ℕ}

def readerOf (a r : Slot k l) : ℂ :=
  (table k)⁻¹ a.1 r.1 * (reader a.2 r.2 : ℂ)

def channel (v : Fin (k+1) → ℂ) (b : Word l) (r : Slot k l) :=
  v r.1 * (row b r.2 : ℂ)

def column (a : Slot k l) := channel (fun i => table k i a.1) a.2

theorem factor (a : Slot k l) (v : Fin (k+1) → ℂ) (b : Word l) :
    readerOf a ⬝ᵥ channel v b =
      ((table k)⁻¹ *ᵥ v) a.1 * ((reader a.2 ⬝ᵥ row b : ℝ) : ℂ) := by
  simp only [readerOf,channel,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem resolve (a : Slot k l) (v : Fin (k+1) → ℂ) (b : Word l) :
    readerOf a ⬝ᵥ channel v b = if a.2 = b then ((table k)⁻¹ *ᵥ v) a.1 else 0 := by
  have eq : reader a.2 ⬝ᵥ row b = if a.2 = b then (1:ℝ) else 0 := by
    convert! read_word a.2 b using 2
  rw [factor,eq]
  split <;> simp

theorem pair (a b : Slot k l) : readerOf a ⬝ᵥ column b = if a = b then 1 else 0 := by
  have he : ((table k)⁻¹ *ᵥ (fun i => table k i b.1)) a.1 = (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) a.1 b.1 := by
    rw [← inverse k]
    rfl
  rw [column,resolve,he,Matrix.one_apply]
  simp only [Prod.ext_iff]
  split <;> simp_all

def unit (a b : Slot k l) := vecMulVec (column a) (readerOf b)

theorem compose (a b c d : Slot k l) :
    unit a b * unit c d = if b = c then unit a d else 0 := by
  unfold unit
  rw [vecMulVec_mul_vecMulVec,pair]
  split
  · rw [one_smul]
  · ext
    simp [vecMulVec]

theorem trace_unit (a b : Slot k l) : (unit a b).trace = if a = b then 1 else 0 := by
  rw [unit,trace_vecMulVec,dotProduct_comm,pair]
  simp only [eq_comm (a := a)]

def crossing (a b c d : Slot k l) := (unit a b * unit d c).trace.re

theorem crossing_eq (a b c d : Slot k l) :
    crossing a b c d = if a = c ∧ b = d then 1 else 0 := by
  rw [crossing,compose]
  by_cases h : b = d
  · by_cases e : a = c <;> simp [h,e,trace_unit]
  · simp [h]

end FieldTarget.Recovery.Joint
end

#print axioms FieldTarget.Recovery.Joint.factor
#print axioms FieldTarget.Recovery.Joint.resolve
#print axioms FieldTarget.Recovery.Joint.pair
#print axioms FieldTarget.Recovery.Joint.compose
#print axioms FieldTarget.Recovery.Joint.trace_unit
#print axioms FieldTarget.Recovery.Joint.crossing_eq
