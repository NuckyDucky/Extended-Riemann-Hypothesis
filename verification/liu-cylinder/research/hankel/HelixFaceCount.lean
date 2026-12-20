import HelixSteps

/-! The exact number of visible grids indistinguishable on a given face. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



variable {ps : List ℕ}

/-- Count whole grids once each, with no multiplicity from different integer starts. -/
def withFace (ps : List ℕ) (N : ℕ) (S : Finset (Fin ps.length)) (g : GridRead ps.length) :=
  {h ∈ pairedSet ps N (· ≠ 0) | matchesOn S h g}

theorem face_count (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m)
    {u : Fin (ps.length+2) → ℕ} (hu : u ∈ assignments (ps.length+2) m)
    (S : Finset (Fin ps.length)) :
    ((withFace ps (3^k*m) S (slotGrid k m u)).ncard : ℤ) =
      floorCount (ps.length+1-S.card) (m / ∏ i ∈ stepsUsed S, u i) := by
  have hb := slot_bijection hi k hm h3
  have he : slotGrid k m '' holding (stepsUsed S) u m =
      withFace ps (3^k*m) S (slotGrid k m u) := by
    ext g
    constructor
    · rintro ⟨v,⟨hv,hh⟩,rfl⟩
      exact ⟨hb.mapsTo hv,(visible_face hi k hm h3 hv hu S).mpr ((steps_held S v u).mp hh)⟩
    · rintro ⟨hg,hz⟩
      obtain ⟨v,hv,rfl⟩ := hb.surjOn hg
      exact ⟨v,⟨hv,(steps_held S v u).mpr ((visible_face hi k hm h3 hv hu S).mp hz)⟩,rfl⟩
  have hs : holding (stepsUsed S) u m ⊆ assignments (ps.length+2) m := fun _ h => h.1
  have hd : (∏ i ∈ stepsUsed S, u i) ∣ m :=
    ⟨_, ((free_product (stepsUsed S) u u (by simp)).trans hu).symm⟩
  have hp := div_pos' (Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩)
  rw [← he,(hb.injOn.mono hs).ncard_image,(free_bij (stepsUsed S) hm hu).ncard_eq,
      (assignment_count _ hp).2,steps_left]

#print axioms face_count
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
