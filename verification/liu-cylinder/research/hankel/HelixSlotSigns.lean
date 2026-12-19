import HelixSlotGrid

/-! The first two factors determine the two signed amplitudes. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

def amplitude (k : ℕ) (v : Fin (d+2) → ℕ) : ℤ := 2 * ((3^k * Fin.tail v 0 : ℕ) : ℤ)

theorem amplitude_pos (k : ℕ) {v : Fin (d+2) → ℕ} (hv : v ∈ assignments (d+2) m)
    (hm : 0 < m) : 0 < amplitude k v := by
  change weight v = m at hv
  have hb : 0 < Fin.tail v 0 := by
    rw [slots_weight] at hv
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero,zero_mul] at hv
    omega
  unfold amplitude
  positivity

theorem slot_signs (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m)
    {v : Fin (ps.length+2) → ℕ} (hv : v ∈ assignments (ps.length+2) m) :
    color (slotGrid k m v) = amplitude k v * chi (v 0) ∧
    firstDiff (slotGrid k m v) = amplitude k v * chi m * chi (Fin.tail v 0) := by
  have hr := slot_member k hv
  rw [slotGrid,color_draw hi (by positivity) hr,first_draw hi (by positivity) hr]
  refine ⟨rfl,?_⟩
  change chi (weight (Fin.tail (Fin.tail v))) * (amplitude k v * chi (v 0)) = _
  have hb : chi (Fin.tail v 0) = 1 ∨ chi (Fin.tail v 0) = -1 :=
    units_of_slots h3 hv (Fin.succ (0 : Fin (ps.length+1)))
  have he : chi m = chi (weight (Fin.tail (Fin.tail v))) * chi (Fin.tail v 0) * chi (v 0) := by
    change weight v = m at hv
    rw [← hv,slots_weight,chi_mul,chi_mul]
  rw [he]
  rcases hb with h|h <;> rw [h] <;> ring

#print axioms amplitude_pos
#print axioms slot_signs
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
