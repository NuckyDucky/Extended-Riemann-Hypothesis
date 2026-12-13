import RecoveryJoint
import RecoverySeries

/-!
# One array for the two fields in a relative quotient

Each entry combines the two series readings. Use different turn slots
for the upper and lower series. The slots are channel addresses, so the
arithmetic class of a prime is not being inferred from a Taylor sample.
-/
noncomputable section
namespace FieldTarget.Recovery
open CylinderWire Joint Filter

def topSlot : Word 1 := encode (w := 1) 0
def baseSlot : Word 1 := encode (w := 1) 1

theorem distinct : topSlot ≠ baseSlot := by
  intro h
  have h01 : (0 : Fin (2^1)) = 1 := encode_injective (w := 1) h
  exact Nat.zero_ne_one (congrArg Fin.val h01)

def packet (u v : ℕ → ℂ) (k n : ℕ) : Slot k 1 → ℂ :=
  channel (data k n u) topSlot + channel (data k n v) baseSlot

def readAt (u v : ℕ → ℂ) (b : Word 1) (k n : ℕ) : ℂ :=
  (n:ℂ)^k * (readerOf (Fin.last k,b) ⬝ᵥ packet u v k n)

theorem top_read (u v : ℕ → ℂ) (k n : ℕ) :
    readAt u v topSlot k n = extract k n u := by
  simp only [readAt,packet,dotProduct_add,resolve,ite_true,ite_eq_right distinct,add_zero,extract]

theorem base_read (u v : ℕ → ℂ) (k n : ℕ) :
    readAt u v baseSlot k n = extract k n v := by
  simp only [readAt,packet,dotProduct_add,resolve,ite_true,ite_eq_right distinct.symm,zero_add,extract]

def side (u v : ℕ → ℂ) (b : Word 1) (s : ℂ) :=
  ∑' k, limUnder atTop (readAt u v b k) * (s-1)^k

theorem top_side (u v : ℕ → ℂ) : side u v topSlot = recover u := by
  funext s
  have he (k) : readAt u v topSlot k = fun n => extract k n u := funext (top_read u v k)
  simp only [side,he,recover,coefficient]

theorem base_side (u v : ℕ → ℂ) : side u v baseSlot = recover v := by
  funext s
  have he (k) : readAt u v baseSlot k = fun n => extract k n v := funext (base_read u v k)
  simp only [side,he,recover,coefficient]

end FieldTarget.Recovery
end

#print axioms FieldTarget.Recovery.distinct
#print axioms FieldTarget.Recovery.top_read
#print axioms FieldTarget.Recovery.base_read
#print axioms FieldTarget.Recovery.top_side
#print axioms FieldTarget.Recovery.base_side
