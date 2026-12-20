import HelixCrossGap

/-! Bound the number of whole turns using the distinct traces alone. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

/-- The bound only needs the number of different observed functions, even when
several labelled grids give the same function. -/
theorem one_unlabelled_count (hi : independent ps) (k : ℕ) (hm : 0 < m) (h3 : ¬3 ∣ m) :
    let U := traces ps.length k m
    ∃ z, (∀ i, z i ≤ U.ncard.choose 2) ∧ Set.InjOn (fun f => f (turns z)) U := by
  let S := slotGrid k (2*m) '' allLabels ps.length m
  have hp : 0 < 2*m := by positivity
  have hn : 0 < 3^k*(2*m) := by positivity
  have hj := slot_bijection hi k hp (twice_coprime h3)
  have sub : allLabels ps.length m ⊆ assignments (ps.length+2) (2*m) := fun _ h => in_double h
  have hu : S ⊆ pairedSet ps (3^k*(2*m)) (· ≠ 0) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hj.mapsTo (sub hx)
  have hf := (visible_finite hi hn).subset hu
  have hg : eligible ps S :=
    ⟨fun _ h => ⟨_,hn,hu h⟩,Or.inr ⟨_,fun _ h => grid_start_mass (hu h).1⟩⟩
  obtain ⟨z,hz,inj⟩ := (either_count hi hf hg).1
  have he : S.ncard = (traces ps.length k m).ncard := by
    rw [trace_tally hi k hm h3]
    exact (hj.injOn.mono sub).ncard_image
  rw [he] at hz
  refine ⟨z,hz,?_⟩
  intro f h g i eq
  have ht := trace_image hi k hm h3
  obtain ⟨u,hu',au⟩ : doubled f ∈ oneTrace k (2*m) true '' allLabels ps.length m :=
    ht ▸ Set.mem_image_of_mem doubled h
  obtain ⟨v,hv',av⟩ : doubled g ∈ oneTrace k (2*m) true '' allLabels ps.length m :=
    ht ▸ Set.mem_image_of_mem doubled i
  have hg' : slotGrid k (2*m) u = slotGrid k (2*m) v := by
    apply inj (Set.mem_image_of_mem _ hu') (Set.mem_image_of_mem _ hv')
    change oneTrace k (2*m) true u (turns z) = oneTrace k (2*m) true v (turns z)
    rw [au,av]
    exact congrArg (fun x : ℤ => 2*x) eq
  apply doubled_inj ps.length
  rw [← au,← av]
  funext j
  exact congrArg Prod.fst (congrFun hg' j)

#print axioms one_unlabelled_count
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
