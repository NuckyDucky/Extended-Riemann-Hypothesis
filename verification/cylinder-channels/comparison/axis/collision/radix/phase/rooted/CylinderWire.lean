import CylinderTwelve
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Ordered products of cylinder rows

The multiplicity compensates the class size on one side only.
The same construction works for a word over all twelve classes or any
injectively coded alphabet, including a single empty word.
-/
namespace FieldTarget.CylinderWire
open CylinderBand.Twelve Matrix Finset
noncomputable section

def dual (i : Idx) (k : Idx) : ℝ := CylinderBand.Twelve.multiplicity i * (M i k / 24)

theorem pair (i j : Idx) : dual i ⬝ᵥ M j = if i = j then 1 else 0 := by
  have hm : CylinderBand.Twelve.multiplicity i ≠ 0 := by
    rcases i with ⟨r,k⟩
    fin_cases k <;> norm_num [CylinderBand.Twelve.multiplicity]
  calc
    _ = CylinderBand.Twelve.multiplicity i * ((∑ k, M i k * M j k) / 24) := by
      simp only [dotProduct, dual, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [row_dot]; split <;> simp [hm]

abbrev Word (w : ℕ) := Fin w → Idx
variable {w : ℕ}

def row (x : Word w) (k : Word w) := ∏ j, M (x j) (k j)
def reader (x : Word w) (k : Word w) := ∏ j, dual (x j) (k j)

theorem read_word (x y : Word w) : reader x ⬝ᵥ row y = if x = y then 1 else 0 := by
  calc
    _ = ∏ j, (dual (x j) ⬝ᵥ M (y j)) := by
      simp only [dotProduct, reader, row, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun j k => dual (x j) k * M (y j) k)).symm
    _ = _ := by simp [pair, Finset.prod_boole, funext_iff]

def unit (x y : Word w) : Matrix (Word w) (Word w) ℝ :=
  vecMulVec (row x) (reader y)

theorem compose (a b c d : Word w) :
    unit a b * unit c d = if b = c then unit a d else 0 := by
  unfold unit
  rw [vecMulVec_mul_vecMulVec, read_word]
  split
  · rw [one_smul]
  · ext
    simp [vecMulVec]

theorem trace_unit (x y : Word w) : (unit x y).trace = if x = y then 1 else 0 := by
  rw [unit, trace_vecMulVec, dotProduct_comm, read_word]
  simp only [eq_comm (a := x)]

def crossing (a b c d : Word w) := (unit a b * unit d c).trace

theorem crossing_eq (a b c d : Word w) :
    crossing a b c d = if a = c ∧ b = d then 1 else 0 := by
  rw [crossing, compose]
  by_cases h : b = d <;> simp [h, trace_unit]

/-- Encode a bit in the residue coordinate of a turn. -/
def encode (x : Fin (2^w)) : Word w := fun i =>
  let u : Fin w → Fin 2 := (Fintype.equivOfCardEq
    (show Fintype.card (Fin (2^w)) = Fintype.card (Fin w → Fin 2) by simp)) x
  ((u i).castLE (by decide), 2)

theorem encode_injective : Function.Injective (encode (w := w)) := by
  intro a b h
  apply (Fintype.equivOfCardEq
    (show Fintype.card (Fin (2^w)) = Fintype.card (Fin w → Fin 2) by simp)).injective
  exact funext fun i => Fin.ext (congrArg (fun z : Idx => z.1.val) (congrFun h i))

theorem binary (a b c d : Fin (2^w)) :
    crossing (encode a) (encode b) (encode c) (encode d) =
      if a = c ∧ b = d then 1 else 0 := by
  simp only [crossing_eq, encode_injective.eq_iff]
end
end FieldTarget.CylinderWire

#print axioms FieldTarget.CylinderWire.pair
#print axioms FieldTarget.CylinderWire.read_word
#print axioms FieldTarget.CylinderWire.compose
#print axioms FieldTarget.CylinderWire.trace_unit
#print axioms FieldTarget.CylinderWire.crossing_eq
#print axioms FieldTarget.CylinderWire.encode_injective
#print axioms FieldTarget.CylinderWire.binary
