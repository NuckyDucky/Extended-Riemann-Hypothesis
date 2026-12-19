import HelixFullRow

/-! Entire middle layers require no added turns from five visits on. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps qs : List ℕ} {k : ℕ}

/-- For a full set of labels, an explicit condition on the layer suffices.
The row uses precisely the bits of the labels. -/
theorem unturned_paint (hi : independent ps) (hj : independent qs)
    (hp : 0 < ps.length) (hd : 2 ≤ qs.length)
    (hc : 4 ≤ (ps.length+k-1).choose (ps.length-1))
    (G : Fin qs.length → GridRead ps.length)
    (hg : Function.Injective G) (he : Set.range G = shade ps (2*3^k) (· < 0)) :
    separates qs 6 (paintedPlan k G) := by
  have ht (i : Fin qs.length) : G i ∈ shade ps (2*3^k) (· < 0) := he ▸ Set.mem_range_self i
  have hf : Set.range (fun i => gridBars k (G i)) =
      ↑(powersetCard ps.length (univ : Finset (Fin (ps.length+k)))) := by
    rw [← gridBars_image hi k,← he]
    ext s
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨G i,Set.mem_range_self i,rfl⟩
    · rintro ⟨g,⟨i,rfl⟩,rfl⟩
      exact Set.mem_range_self i
  apply binary_exact hj hd
  · apply layer_witnesses (t:=ps.length)
    · exact fun i j e => hg (gridBars_inj hi k (ht i) (ht j) e)
    · intro i
      exact (mem_powersetCard.mp ((paint_bijection hi k).mapsTo (ht i))).2
  · exact fun l => hc.trans (full_row hp hf l)

/-- Every visit of a middle layer on five or more visits reaches at least
four axes. In fact the bound is at least m-1. -/
theorem middle_density (hm : 5 ≤ m) : m-1 ≤ (m-1).choose (m/2-1) := by
  have aux (t : ℕ) (ht : 1 ≤ t) (hl : t ≤ (m-1)/2) : m-1 ≤ (m-1).choose t := by
    induction t,ht using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  exact aux _ (by omega) (by omega)

/-- Sharp capacity with every exponent in {0,1}. The only ordering
choice is the assignment of the smaller grids to the axes. -/
theorem middle_binary_capacity (hi : independent ps) (hj : independent qs)
    (hm : ps.length = (ps.length+k)/2) (hm' : 5 ≤ ps.length+k)
    (hd : 2 ≤ qs.length) (hl : qs.length = (ps.length+k).choose ps.length) :
    (∃ G : Fin qs.length → GridRead ps.length,
      Function.Injective G ∧ Set.range G = shade ps (2*3^k) (· < 0) ∧
      (∀ l i, paintedPlan k G l i ≤ 1) ∧ separates qs 6 (paintedPlan k G)) ∧
    IsGreatest (reachableAxes (ps.length+k) 0) qs.length := by
  obtain ⟨G,hg,he⟩ := label_layer hi hl
  have hc := middle_density hm'
  rw [← hm] at hc
  refine ⟨⟨G,hg,he,?_,unturned_paint hi hj (by omega) hd
    (le_trans (by omega) hc) G hg he⟩,(full_painted_capacity hi hj hm hd hl).2⟩
  intro l i
  unfold paintedPlan binaryPlan
  split <;> decide

#print axioms unturned_paint
#print axioms middle_density
#print axioms middle_binary_capacity
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
