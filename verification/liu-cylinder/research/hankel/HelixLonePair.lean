import HelixBinaryCapacity

/-! Two competing count functions supported on the same prime axis. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps : List ℕ}

/-- A single factor on a single axis. -/
def lone (i : Fin d) (a : ℕ) (j : Fin d) := if j = i then a else 1

theorem lone_weight (i : Fin d) (a : ℕ) : weight (lone i a) = a := by
  simp [weight,lone]

theorem lone_visit (i : Fin d) (a : ℕ) (e : Fin d → ℕ) :
    weight (lone i a + e) = (a + e i) * ∏ j ∈ univ.erase i, (1 + e j) := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i)]
  refine congrArg₂ (· * ·) (by simp [lone]) (prod_congr rfl fun j hj => ?_)
  simp [lone,(mem_erase.mp hj).1]

/-- Both functions come from actual starts on ellipse A. -/
theorem lone_examples (hi : independent ps) (i : Fin ps.length) :
    ∃ f ∈ allTraces ps 6, ∃ g ∈ allTraces ps 6,
      model 6 (lone i 2) 6 0 f ∧ model 6 (lone i 3) 4 8 g := by
  let a : Mark ps.length := (lone i 2,0)
  let b : Mark ps.length := (lone i 3,4)
  have ha : a ∈ marks ps.length 6 := by
    refine ⟨1,3,?_,?_⟩ <;> norm_num [a,lone_weight,chi]
  have hb : b ∈ marks ps.length 6 := by
    refine ⟨2,1,?_,?_⟩ <;> norm_num [b,lone_weight,chi]
  let first : Mark ps.length → Trace ps.length := fun r e => (draw 6 r e).1
  have hmem (r : Mark ps.length) (hr : r ∈ marks ps.length 6) : first r ∈ allTraces ps 6 := by
    left
    refine ⟨draw 6 r,?_,rfl⟩
    rw [grids_image hi (by decide)]
    exact ⟨r,hr,rfl⟩
  refine ⟨first a,hmem a ha,first b,hmem b hb,?_,?_⟩
  · refine ⟨by rw [lone_weight];decide,by decide,by rw [lone_weight];decide,fun j => ?_⟩
    obtain ⟨h,k⟩ := read_shift hi (by decide) ha j
    dsimp only [a,pairMass,pairDiff] at h k
    rw [lone_weight] at h
    dsimp only [level,first,a]
    omega
  · refine ⟨by rw [lone_weight];decide,by decide,by rw [lone_weight];decide,fun j => ?_⟩
    obtain ⟨h,k⟩ := read_shift hi (by decide) hb j
    dsimp only [b,pairMass,pairDiff] at h k
    rw [lone_weight] at h
    dsimp only [level,first,b]
    omega

#print axioms lone_weight
#print axioms lone_visit
#print axioms lone_examples
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
