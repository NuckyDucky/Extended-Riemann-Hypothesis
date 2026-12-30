import GreenWordOrder
import RecursivePaint

/-! Distinct axes tag positions, even when early timestamps truncate to zero.
The two signs are the Hamilton units i and j. -/
noncomputable section
namespace GreenWordPaint
open PrimeHorn FieldTarget GreenPreviousSigns GreenRankCarry RecursivePaint

def time (Q k : ℕ) (i : Fin (Q+1)) := k+1-(Q-i.val)
def letter (P : PlaceChoices) (Q k : ℕ) (i : Fin (Q+1)) :=
  label (paint P) (time Q k i)

theorem last (P : PlaceChoices) (Q k : ℕ) :
    letter P Q k (Fin.last Q) = GreenPrimeTest.orient k := by
  simpa [letter, time] using GreenWordOrder.live P k

theorem binary (P : PlaceChoices) (Q k : ℕ) (i : Fin (Q+1)) :
    letter P Q k i = 1 ∨ letter P Q k i = -1 := by
  rw [letter, live_label]
  split <;> simp

def encode (x : ℝ) : Quaternion ℝ := ⟨0,(1+x)/2,(1-x)/2,0⟩
def decode (q : Quaternion ℝ) : ℝ := q.imI - q.imJ

theorem recover (x : ℝ) : decode (encode x) = x := by
  change (1+x)/2 - (1-x)/2 = x
  ring

def record {n : ℕ} (f : Fin n → ℝ) :=
  word (fun _ : Fin n => 0) (fun i => encode (f i)) (List.finRange n)

def block (P : PlaceChoices) (Q k : ℕ) := record (letter P Q k)

theorem read_record {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    decode (coeff (fun _ : Fin n => 0) (record f) {i}) = f i := by
  rw [record, read_word _ _ _ (List.nodup_finRange n) (List.mem_finRange i), recover]

theorem read (P : PlaceChoices) (Q k : ℕ) (i : Fin (Q+1)) :
    decode (coeff (fun _ : Fin (Q+1) => 0) (block P Q k) {i}) = letter P Q k i :=
  read_record _ _

theorem faithful {n : ℕ} : Function.Injective (record (n := n)) := by
  intro f g e
  funext i
  rw [← read_record f i, e, read_record]

theorem pair (f : Fin 2 → ℝ) :
    coeff (fun _ : Fin 2 => 0) (record f) Finset.univ = encode (f 0) * encode (f 1) := by
  rw [record, coeff_word _ _ _ (List.nodup_finRange 2)]
  have hall : (Finset.univ : Finset (Fin 2)) ⊆ (List.finRange 2).toFinset :=
    fun i _ => List.mem_toFinset.mpr (List.mem_finRange i)
  rw [ite_eq_left hall, show List.finRange 2 = [0,1] by decide]
  simp

theorem opposite_order :
    (coeff (fun _ : Fin 2 => 0) (record ![1,-1]) Finset.univ).imK = 1 ∧
    (coeff (fun _ : Fin 2 => 0) (record ![-1,1]) Finset.univ).imK = -1 := by
  rw [pair, pair]
  norm_num [encode, Quaternion.imK_mul]

#print axioms last
#print axioms binary
#print axioms recover
#print axioms read_record
#print axioms read
#print axioms faithful
#print axioms pair
#print axioms opposite_order
end GreenWordPaint
