import HelixChoose

/-! Choose one ellipse and one offset before seeing the unknown visible grid. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}



variable {ps : List ℕ}

/-- The candidate heights can vary as long as there are two directions.
With one or zero directions we require a single fixed height. -/
def eligible (ps : List ℕ) (S : Set (GridRead ps.length)) : Prop :=
  (∀ g ∈ S, ∃ N, 0 < N ∧ g ∈ pairedSet ps N (· ≠ 0)) ∧
  ((∃ i j : Fin ps.length, i ≠ j) ∨
    ∃ N : ℕ, ∀ g ∈ S, pairMass (g 0) = 2 * (N:ℤ))

theorem sample_population (hi : independent ps) {S : Set (GridRead ps.length)}
    (hf : S.Finite) (hg : eligible ps S) {c : ℤ} (hc : c ≠ 0) :
    ∃ z, (∀ i, z i ≤ S.ncard.choose 2) ∧ Set.InjOn (fun g => sample c g z) S := by
  have describe (g) (h : g ∈ S) :
      ∃ N, 0 < N ∧ ∃ r ∈ litMarks ps.length N, draw N r = g := by
    obtain ⟨N,hN,hm⟩ := hg.1 g h
    rw [← lit_image hi hN] at hm
    exact ⟨N,hN,hm⟩
  apply choose_sample hf (sample c)
  · intro u hu v hv he
    obtain ⟨N,hN,r,hr,rfl⟩ := describe u hu
    obtain ⟨M,hM,s,hs,rfl⟩ := describe v hv
    have hnm : N = M := by
      rcases hg.2 with ⟨i,j,hij⟩|⟨_,hk⟩
      · exact same_size hi hN hM hr.1 hs.1 c hij he
      · have h := (hk _ hu).trans (hk _ hv).symm
        rw [start_mass hi hN hr.1,start_mass hi hM hs.1] at h
        omega
    subst M
    exact sample_injective hi hN hr hs hc he
  · intro u hu v hv
    obtain ⟨N,hN,r,hr,rfl⟩ := describe u hu
    obtain ⟨M,hM,s,hs,rfl⟩ := describe v hv
    exact sample_two hi hN hM hr.1 hs.1 c

theorem either_count (hi : independent ps) {S : Set (GridRead ps.length)}
    (hf : S.Finite) (hg : eligible ps S) :
    (∃ z, (∀ i, z i ≤ S.ncard.choose 2) ∧ Set.InjOn (fun g : GridRead ps.length => (g (turns z)).1) S) ∧
    (∃ z, (∀ i, z i ≤ S.ncard.choose 2) ∧ Set.InjOn (fun g : GridRead ps.length => (g (turns z)).2) S) := by
  constructor
  · obtain ⟨z,hz,h⟩ := sample_population hi hf hg (show (2:ℤ) ≠ 0 by decide)
    refine ⟨z,hz,fun u hu v hv he => h hu hv ?_⟩
    simpa only [sample_left] using congrArg (fun a : ℤ => 3*a) he
  · obtain ⟨z,hz,h⟩ := sample_population hi hf hg (show (-1:ℤ) ≠ 0 by decide)
    refine ⟨z,hz,fun u hu v hv he => h hu hv ?_⟩
    simpa only [sample_right] using congrArg (fun a : ℤ => 3*a) he

#print axioms sample_population
#print axioms either_count
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
