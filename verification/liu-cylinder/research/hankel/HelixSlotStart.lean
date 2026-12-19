import HelixSlotPerm

/-! At fixed height the initial pair remembers exactly one of the ordered factors. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


open Crossing
variable {ps : List ℕ}

theorem grid_start_mass {g : GridRead ps.length} (hg : g ∈ grids ps N) :
    (g 0).1 + 2 * (g 0).2 = 2 * (N:ℤ) := by
  obtain ⟨n,_,hn,rfl⟩ := hg
  simpa [observe,scale,pair,mass] using hn

theorem slot_abs (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m)
    {v : Fin (ps.length+2) → ℕ} (hv : v ∈ assignments (ps.length+2) m) :
    |firstDiff (slotGrid k m v)| = 2 * (3:ℤ)^k * v 1 := by
  have hub : |chi (Fin.tail v 0)| = 1 := by
    rcases units_of_slots h3 hv 1 with h|h <;>
      change chi (Fin.tail v 0) = _ at h <;> simp [h]
  have hum : |chi m| = 1 := by rcases chi_unit h3 with h|h <;> simp [h]
  rw [(slot_signs hi k hm h3 hv).2,abs_mul,abs_mul,hum,hub,
      abs_of_pos (amplitude_pos k hv hm),mul_one,mul_one,amplitude]
  push_cast
  rw [← mul_assoc]
  rfl

theorem slot_first_iff (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m)
    {u v : Fin (ps.length+2) → ℕ} (hu : u ∈ assignments (ps.length+2) m)
    (hv : v ∈ assignments (ps.length+2) m) :
    slotGrid k m u 0 = slotGrid k m v 0 ↔ u 1 = v 1 := by
  constructor
  · intro he
    have hf : firstDiff (slotGrid k m u) = firstDiff (slotGrid k m v) := by rw [firstDiff,he,firstDiff]
    have h := congrArg abs hf
    rw [slot_abs hi k hm h3 hu,slot_abs hi k hm h3 hv] at h
    exact_mod_cast mul_left_cancel₀ (by positivity : 2 * (3:ℤ)^k ≠ 0) h
  · intro he
    have ha := grid_start_mass ((slot_bijection hi k hm h3).mapsTo hu).1
    have hb := grid_start_mass ((slot_bijection hi k hm h3).mapsTo hv).1
    have hf : firstDiff (slotGrid k m u) = firstDiff (slotGrid k m v) := by
      change Fin.tail u 0 = Fin.tail v 0 at he
      rw [(slot_signs hi k hm h3 hu).2,(slot_signs hi k hm h3 hv).2,amplitude,amplitude,he]
    unfold firstDiff at hf
    apply Prod.ext <;> omega

#print axioms grid_start_mass
#print axioms slot_abs
#print axioms slot_first_iff
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
