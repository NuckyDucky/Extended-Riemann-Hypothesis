import HelixOpenings

/-! Exactly how many whole grids can share the same opening pair? -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

def withOpening (ps : List ℕ) (N : ℕ) (z : ℤ × ℤ) :=
  {g ∈ pairedSet ps N (· ≠ 0) | g 0 = z}

theorem opening_count (hi : independent ps) (k : ℕ) (hm : 0 < m)
    (h3 : ¬3 ∣ m) (ht : t ∈ m.divisors) :
    ((withOpening ps (3^k*m) (firstWith ps.length k m t)).ncard : ℤ) =
      floorCount (ps.length+1) (m/t) := by
  let σ : Equiv.Perm (Fin (ps.length+2)) := Equiv.swap 0 1
  have hs (v : Fin (ps.length+2) → ℕ) : (v ∘ σ) 1 = v 0 := by simp [σ]
  have hb := slot_permute hi k hm h3 σ
  have he : (fun v => slotGrid k m (v ∘ σ)) '' headPart (ps.length+1) m t =
      withOpening ps (3^k*m) (firstWith ps.length k m t) := by
    rw [head_part ht]
    ext g
    constructor
    · rintro ⟨v,⟨hv,hh⟩,rfl⟩
      refine ⟨hb.mapsTo hv,?_⟩
      exact (slot_first_iff hi k hm h3 ((slot_shuffle σ).mapsTo hv) (single_member _ ht)).mpr
        ((hs v).trans (hh.trans (single_index _ _ _).symm))
    · rintro ⟨hg,hz⟩
      obtain ⟨v,hv,rfl⟩ := hb.surjOn hg
      have hh := (slot_first_iff hi k hm h3 ((slot_shuffle σ).mapsTo hv) (single_member _ ht)).mp hz
      rw [hs,single_index] at hh
      exact ⟨v,⟨hv,hh⟩,rfl⟩
  have hs' : headPart (ps.length+1) m t ⊆ assignments (ps.length+2) m := by
    rw [head_part ht]
    exact fun _ h => h.1
  rw [← he,(hb.injOn.mono hs').ncard_image,headPart,
    Set.ncard_image_of_injective _ (head_inj t (ps.length+1))]
  exact (assignment_count _ (div_pos' ht)).2

#print axioms opening_count
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
