import HelixSlotsOnto

/-! An ordered factorization parametrizes a whole grid, including both readings. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


def slotGrid (k m : ℕ) (v : Fin (d+2) → ℕ) := draw (3^k*m) (slotMark k v)

theorem lit_image {ps : List ℕ} (hi : independent ps) (hN : 0 < N) :
    draw N '' litMarks ps.length N = pairedSet ps N (· ≠ 0) := by
  rw [pairedSet,grids_image hi hN]
  ext g
  constructor
  · rintro ⟨r,⟨hr,hp⟩,rfl⟩
    refine ⟨⟨r,hr,rfl⟩,?_⟩
    rwa [paired_draw hi hN hr]
  · rintro ⟨⟨r,hr,rfl⟩,hp⟩
    rw [paired_draw hi hN hr] at hp
    exact ⟨r,⟨hr,hp⟩,rfl⟩

theorem slot_bijection {ps : List ℕ} (hi : independent ps) (k : ℕ)
    (hm : 0 < m) (h3 : ¬3 ∣ m) :
    Set.BijOn (slotGrid k m) (assignments (ps.length+2) m)
      (pairedSet ps (3^k*m) (· ≠ 0)) := by
  have he : slotGrid k m '' assignments (ps.length+2) m =
      pairedSet ps (3^k*m) (· ≠ 0) := by
    rw [← lit_image hi (by positivity),← slot_image _ k hm h3,Set.image_image]
    rfl
  refine ⟨fun v hv => he ▸ Set.mem_image_of_mem (slotGrid k m) hv,?_,he.ge⟩
  intro u hu v hv h
  apply slots_inj k hm h3 hu hv
  exact marks_injective hi (by positivity) (slot_member k hu) (slot_member k hv) h

#print axioms lit_image
#print axioms slot_bijection
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
