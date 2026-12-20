import HelixPaintBijection

/-! How an old negative grid programs a new axis. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ps qs : List ℕ} {k : ℕ}

/-- Put a distinct negative grid on each axis. Within each column, visit
the bars in phase 1 and the other positions in phase 0. -/
def paintedPlan (k : ℕ) (G : Fin t → GridRead d) : Fin (d+k) → Fin t → ℕ :=
  binaryPlan (fun i => gridBars k (G i))

/-- All assignments of distinct negative grids work, after adding whole turns. -/
theorem painted_design (hi : independent ps) (hj : independent qs) (hd : 2 ≤ qs.length)
    (G : Fin qs.length → GridRead ps.length) (hg : Function.Injective G)
    (hc : ∀ i, G i ∈ shade ps (2*3^k) (· < 0)) :
    ∃ z : Fin (ps.length+k) → Fin qs.length → ℕ,
      (∀ l i, z l i ≤ (phase (paintedPlan k G l) '' allTraces qs 6).ncard.choose 2) ∧
      separates qs 6 (fun l => paintedPlan k G l + turns (z l)) := by
  have hm : witnesses (fun i => gridBars k (G i)) := by
    apply layer_witnesses (t:=ps.length)
    · exact fun i j e => hg (gridBars_inj hi k (hc i) (hc j) e)
    · intro i
      exact (mem_powersetCard.mp ((paint_bijection hi k).mapsTo (hc i))).2
  have hh : coversThin (paintedPlan k G) := binary_covers hd hm
  exact realize_cover hj (by decide)
    (hh.covers (N:=6) (by decide) (by decide +kernel) (by decide +kernel))

/-- A full layer can always be assigned, in any order. -/
theorem label_layer (hi : independent ps) (hl : t = (ps.length+k).choose ps.length) :
    ∃ G : Fin t → GridRead ps.length, Function.Injective G ∧
      Set.range G = shade ps (2*3^k) (· < 0) := by
  let layer := powersetCard ps.length (univ : Finset (Fin (ps.length+k)))
  have hcard : Fintype.card (Fin t) = Fintype.card (↥layer) := by
    simpa [layer,card_powersetCard] using hl
  let e := Fintype.equivOfCardEq hcard
  have h := paint_bijection hi k
  have hlabel (i : Fin t) : ∃ g ∈ shade ps (2*3^k) (· < 0), gridBars k g = (e i).val :=
    h.surjOn (e i).property
  choose G hg he using hlabel
  refine ⟨G,?_,?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext ((he i).symm.trans ((congrArg _ hij).trans (he j))))
  · ext g
    constructor
    · rintro ⟨i,rfl⟩
      exact hg i
    · intro hh
      let x : ↥layer := ⟨gridBars k g,h.mapsTo hh⟩
      obtain ⟨i,hi⟩ := e.surjective x
      exact ⟨i,h.injOn (hg i) hh ((he i).trans (congrArg Subtype.val hi))⟩

/-- When d is the middle size, the painted visits attain the universal
upper bound, simultaneously for any independent choice of source and target axes. -/
theorem full_painted_capacity (hi : independent ps) (hj : independent qs)
    (hm : ps.length = (ps.length+k)/2) (hd : 2 ≤ qs.length)
    (hl : qs.length = (ps.length+k).choose ps.length) :
    (∃ G : Fin qs.length → GridRead ps.length,
      Function.Injective G ∧ Set.range G = shade ps (2*3^k) (· < 0) ∧
        ∃ z : Fin (ps.length+k) → Fin qs.length → ℕ,
          separates qs 6 (fun l => paintedPlan k G l + turns (z l))) ∧
    IsGreatest (reachableAxes (ps.length+k) 0) qs.length := by
  obtain ⟨G,hg,he⟩ := label_layer hi hl
  obtain ⟨z,_,hz⟩ := painted_design hi hj hd G hg
    (k:=k) (fun i => he ▸ Set.mem_range_self i)
  refine ⟨⟨G,hg,he,z,hz⟩,?_⟩
  have hx : qs.length = (ps.length+k).choose ((ps.length+k)/2) := by
    rw [← hm]
    exact hl
  have h2 : 2 ≤ ps.length+k := by
    by_contra! h
    have h0 : ps.length = 0 := by omega
    rw [h0,Nat.choose_zero_right] at hl
    omega
  rw [hx]
  exact greatest_dimension 0 h2

#print axioms painted_design
#print axioms label_layer
#print axioms full_painted_capacity
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
