import HelixWitness
import HelixCutoff

/-! The exact two starts drawn in the triangle. For any allowed word of
prime steps, the residues of its three step counts decide separation. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Cube
open Crossing

theorem fresh13 : free axes 13 ∧ mass 13 = 4 ∧ diff 13 = -2 := by
  refine ⟨?_,?_⟩
  · intro p hp
    simp [axes] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · norm_num [mass,diff,seeds.1,seeds.2.1]

theorem masks174 (k : Fin 3 → ℕ) :
    observe axes 393588 k ≠ observe axes 1786284 k ↔
      ∀ i, k i % 3 ≠ 0 := by
  have hv := visible_iff axes_ok fresh13.1 (fresh axes_ok).1
    (fresh13.2.1.trans seed59.2.symm) (by rw [fresh13.2.2,seed59.1];decide) seed k
  rw [show scale axes seed = 30276 by decide +kernel,
      show (30276:ℤ)*13 = 393588 by decide,
      show (30276:ℤ)*59 = 1786284 by decide] at hv
  rw [hv]
  apply forall_congr'
  intro i
  unfold seed
  omega

theorem earliest174 :
    observe axes 393588 diagonal = (84,86) ∧
    observe axes 1786284 diagonal = (88,84) ∧
    ∀ k, observe axes 393588 k ≠ observe axes 1786284 k →
      174 ∣ scale axes k ∧ 174 ≤ scale axes k := by
  have hx := congrArg (fun p => p.2.2.2.2) two_starts.1
  have hy := congrArg (fun p => p.2.2.2.2) two_starts.2
  refine ⟨?_,?_,?_⟩
  · rw [observe,locations.2.2]
    exact hx
  · rw [observe,locations.2.2]
    exact hy
  · intro k h
    have hl : ∀ i, diagonal i ≤ k i := by
      intro i
      have : k i % 3 ≠ 0 := (masks174 k).mp h i
      change 1 ≤ k i
      omega
    rw [← locations.2.2]
    exact ⟨scale_dvd axes _ _ hl,scale_mono axes_ok _ _ hl⟩

/-- Even knowing the initial height 108 does not lower the sharp cutoff. -/
theorem height108_cutoff (bound : ℤ) :
    (∀ x y : ℤ, 0 < x → 0 < y → mass x = 108 → mass y = 108 →
      (∀ k, scale axes k ≤ bound → observe axes x k = observe axes y k) →
      ∀ k, observe axes x k = observe axes y k) ↔ 174 ≤ bound := by
  constructor
  · intro h
    by_contra! hb
    obtain ⟨x,y,hx,hy,mx,my,hs,hd⟩ := last_pair axes_ok
    have hp : (axes.prod:ℤ) = 174 := by decide
    have hm : (4:ℤ)*3^axes.length = 108 := by decide
    rw [hm] at mx my
    rw [hp] at hs
    exact hd (h x y hx hy mx my (fun k hk => hs k (hk.trans_lt hb)) _)
  · intro h x y hx hy _ _ hs
    exact (cutoff_iff axes_ok bound).mpr h x y hx hy hs

#print axioms masks174
#print axioms earliest174
#print axioms height108_cutoff
end FieldTarget.CylinderThesis.Ellipse.Corners.Cube
