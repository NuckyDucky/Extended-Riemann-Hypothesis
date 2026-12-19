import HelixOneCount

/-! One count for all visible grids at fixed height or, with two axes, all visible grids below a ceiling. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



variable {ps : List ℕ}

def visibleUpTo (ps : List ℕ) (H : ℕ) : Set (GridRead ps.length) :=
  ⋃ n ∈ Set.Icc 1 H, pairedSet ps n (· ≠ 0)

theorem visible_finite (hi : independent ps) (hN : 0 < N) :
    (pairedSet ps N (· ≠ 0)).Finite := by
  rw [← lit_image hi hN]
  exact ((finite_marks _ hN).subset (show litMarks ps.length N ⊆ marks ps.length N
    from fun _ h => h.1)).image _

theorem at_height (hi : independent ps) (hN : 0 < N) {c : ℤ} (hc : c ≠ 0) :
    let S := pairedSet ps N (· ≠ 0)
    ∃ z, (∀ i, z i ≤ S.ncard.choose 2) ∧ Set.InjOn (fun g => sample c g z) S := by
  apply sample_population hi (visible_finite hi hN) _ hc
  exact ⟨fun _ h => ⟨N,hN,h⟩,Or.inr ⟨N,fun _ hg => grid_start_mass hg.1⟩⟩

theorem bounded_visible (hi : independent ps) (hd : 2 ≤ ps.length) (H : ℕ) :
    (visibleUpTo ps H).Finite ∧ eligible ps (visibleUpTo ps H) := by
  have cover (g) (hg : g ∈ visibleUpTo ps H) :
      ∃ N, 0 < N ∧ g ∈ pairedSet ps N (· ≠ 0) := by
    obtain ⟨n,hs⟩ := Set.mem_iUnion.mp hg
    obtain ⟨hn,hm⟩ := Set.mem_iUnion.mp hs
    exact ⟨n,hn.1,hm⟩
  have h : (⟨0,by omega⟩ : Fin ps.length) ≠ ⟨1,by omega⟩ := by
    intro he
    have := congrArg Fin.val he
    contradiction
  refine ⟨?_,cover,Or.inl ⟨_,_,h⟩⟩
  exact (Set.finite_Icc 1 H).biUnion (fun n hn => visible_finite hi hn.1)

theorem below_height (hi : independent ps) (hd : 2 ≤ ps.length) (H : ℕ)
    {c : ℤ} (hc : c ≠ 0) :
    let S := visibleUpTo ps H
    ∃ z, (∀ i, z i ≤ S.ncard.choose 2) ∧ Set.InjOn (fun g => sample c g z) S :=
  sample_population hi (bounded_visible hi hd H).1 (bounded_visible hi hd H).2 hc

#print axioms visible_finite
#print axioms at_height
#print axioms bounded_visible
#print axioms below_height
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
